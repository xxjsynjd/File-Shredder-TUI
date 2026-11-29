#!/usr/bin/env python3
# fileshredder.py
# ✅ 镂空检测：目录/文件不存在时不再抛异常退出，状态栏提示 + 自动回退最近可用父目录
# ✅ 保留：中文输入 / Termux 触屏点击与滚动 / 动态底部按钮 / erase+dirty 防闪烁 / :select 多条件
# ✅ v14.31：大目录/大扫描不再卡 —— scandir 单次 stat、目录展开搬到后台、ClamAV 分批/流式真进度
# ✅ v14.32：clamd 连不上不再空转 200000 次 —— 单文件探测(--fdpass 重试)、没守护进程自动回退 clamscan
# ✅ v14.33：虚拟硬盘不挂载直接开文件系统 —— RAW/VMDK(flat,sparse)/VHD(固定) + MBR/GPT/EBR
#            + FAT12/16/32 读写（建/删/改名/编辑）+ ext2/3/4 只读浏览，扇区级改镜像、不碰内核挂载
# ✅ v14.34：新建菜单 —— 文件夹、文本文档（建完直接进编辑器）、公文包（desktop.ini CLSID +
#            Briefcase Database）、VCF 联系人；文件夹可在镜像/压缩包内部建（ZIP 完整读写，TAR 只读）
# ✅ v14.35：镜像/压缩包改成“列表选中 → 菜单直接打开”，不再弹路径输入；VMDK 类型描述改英文
# ✅ v14.44：VFS 音乐播放器 —— MP3/FLAC/WAV/AAC/OGG/M4A 标签+封面+ffprobe 时长；
#            mpv(IPC)/ffplay 后端；字符块封面；鼠标/触屏进度条、音量条与按钮
# ✅ v14.43：NTFS 大目录写入 —— $INDEX_ALLOCATION 的 INDX 叶块直接插入/删除条目；叶块满回退 $INDEX_ROOT
# ✅ v14.42：VFS 内部 File 菜单 —— 复制/剪切/粘贴/全选/粉碎删除/新建/属性/
#            打开方式（临时解压到临时文件夹，外部程序退出后写回）
# ✅ v14.41：NTFS 目录枚举修复 —— 命名 $I30 INDEX_ALLOCATION + 根目录 $MFT 兜底
# ✅ v14.40：传输窗口按钮支持鼠标/触屏点击（暂停/取消/最小化/底部方块按钮）
# ✅ v14.39：传输窗口动画 —— 复制两个文件分开，移动一个文件滑到另一边
# ✅ v14.38：复制/移动预检 —— 超过 1500 个文件或 20 MB 弹传输窗口（扫描/暂停/取消/最小化/速度/ETA）
# ✅ v14.37：NTFS 写入 —— 覆盖已有文件、新建/删除/改名常驻小文件（走 $MFT 位图 + $INDEX_ROOT 排序插入）
# ✅ v14.36：文件系统全家桶 —— NTFS 只读（$MFT/属性/runlist/$INDEX_ROOT+ALLOCATION）、
#            exFAT 只读（entry set/FAT/NoFatChain/bitmap）、ISO9660 只读（Joliet/Rock Ridge）
import curses
import fnmatch
import json
import os
import secrets
import sys
import subprocess
import re
import shlex
import shutil
import stat
import time
import unicodedata
from datetime import datetime
from pathlib import Path
import select
import struct
import tempfile
import zipfile
import tarfile
import io
import signal
import socket
import threading

PAT_PASS = re.compile(r"pass\s+(\d+)/(\d+)")
PAT_SIZE_OLD = re.compile(r"([+-]?\d+)([KMG])")
PAT_MTIME_OLD = re.compile(r"([+-]?\d+)")
PAT_SIZE_INTERVAL = re.compile(r"\[(.*?),(.*?)\]")
PAT_MDATE = re.compile(r"([<>]?=?)(\d{4}-\d{2}-\d{2})")

VERSION = "v14.44"

# 标签页色彩标记：0=默认（不染色），1..6 用 curses color pair 41..46
TAB_COLOR_NAMES = ("默认", "绿", "黄", "蓝", "紫", "红", "青")
TAB_COLOR_PAIRS = (0, 41, 42, 43, 44, 45, 46)

# 菜单栏：标题 / (显示文本, 快捷键提示, 动作名)
MENUS = [
    ("File", [
        ("新建标签页", "^T", "new_tab"),
        ("在当前目录开新标签", "", "dup_tab"),
        ("打开", "ALT+O", "open"),
        ("打开路径…", ":cd", "open_path"),
        ("新建 ▶ 文件夹…", "^N", "mkdir"),
        ("新建 ▶ 文本文档（并进编辑器）", "", "new_text"),
        ("新建 ▶ 公文包", "", "new_brief"),
        ("新建 ▶ 联系人名片 (.vcf)", "", "new_vcf"),
        ("复制选中", "^C", "copy"),
        ("剪切选中", "^X", "cut"),
        ("粘贴到当前目录", "^V", "paste"),
        ("粉碎选中", "BS", "shred"),
        ("属性 / 重命名", "ALT+ENTER", "props"),
        ("文件夹属性", "", "dirprops"),
        ("文件夹显示选项…", "", "folderopts"),
        ("导出文件树为 HTML…", "", "export_html"),
        ("退出", "q", "quit"),
    ]),
    ("Edit", [
        ("全选", "A", "select_all"),
        ("取消全选", "", "clear_sel"),
        ("反选", "", "invert_sel"),
        ("复制", "^C", "copy"),
        ("剪切", "^X", "cut"),
        ("粘贴", "^V", "paste"),
        ("清空剪贴板", "", "clear_clip"),
        ("重命名（光标项）…", "F2", "rename"),
        ("彻底删除选中（不覆写）", "SHIFT+DELETE", "permdelete"),
        ("递归搜索…", "^F", "find"),
        ("打开方式…（列出可用程序）", "ALT+R", "openwith"),
    ]),
    ("View", [
        ("文件夹显示选项…", "", "folderopts"),
        ("显示隐藏的文件 开/关", "", "toggle_hidden"),
        ("隐藏已知扩展名 开/关", "", "toggle_ext"),
        ("文件夹优先排序 开/关", "", "toggle_dirsfirst"),
        ("切换排序方式", "S", "cycle_sort"),
        ("刷新列表", "R", "refresh"),
        ("智能刷新（只重扫变化）", "F5", "smart_refresh"),
        ("返回上一级目录", "ALT+←", "up_dir"),
        ("历史后退", "ALT+BS", "back"),
        ("历史前进", "ALT+→", "fwd"),
        ("递归搜索…", "^F", "find"),
        ("属性面板", "ALT+ENTER", "props"),
    ]),
    ("Tools", [
        ("启动 GoTTY（小窗设置程序 / 参数）…", "", "gotty"),
        ("启动 File Browser 网页文件浏览器…", "", "filebrowser"),
        ("高级打开方式（自选程序 + 启动参数）…", "", "advopen"),
        ("在新 Termux / QT / XFCE 终端标签页中打开", "", "newterm"),
        ("运行中的服务…（可停止）", "", "services"),
    ]),
    ("Window", [
        ("新建标签页", "^T", "new_tab"),
        ("关闭当前标签页", "^W", "close_tab"),
        ("下一个标签页", "", "next_tab"),
        ("上一个标签页", "", "prev_tab"),
        ("重命名当前标签页…", "ALT+T", "tab_rename"),
        ("标签颜色（循环）", "ALT+C", "tab_color"),
        ("标签页列表…", "", "tab_list"),
    ]),
    ("Root", [
        ("磁盘 ▶ 磁盘检测（坏块/坏扇区）", "", "root_menu"),
        ("磁盘 ▶ 分区设备管理…", "", "root_menu"),
        ("镜像 / 压缩包 ▶ 打开选中项（不挂载）", "", "vfs_load"),
        ("镜像 / 压缩包 ▶ 关闭", "", "vfs_unload"),
    ]),
    ("Help", [
        ("键位帮助", "?", "help"),
        ("关于", ":about", "about"),
        ("偏好设置", ":about:preferences", "prefs"),
        ("版本", "", "version"),
    ]),
]


def shred_single_file_python(file_path, passes=2, chunk_size=1024 * 1024):
    if not os.path.isfile(file_path):
        yield (0, "skip:not a file")
        return
    try:
        file_size = os.path.getsize(file_path)
        if file_size == 0:
            os.remove(file_path)
            yield (100, "OK:empty removed")
            return
        with open(file_path, "r+b") as f:
            for pass_no in range(passes):
                f.seek(0)
                written = 0
                while written < file_size:
                    to_write = min(chunk_size, file_size - written)
                    f.write(secrets.token_bytes(to_write))
                    written += to_write
                    yield (int(written / file_size * 100), f"Pass {pass_no + 1}/{passes} writing")
                f.flush()
                os.fsync(f.fileno())
        os.remove(file_path)
        yield (100, "✅ File shredded & deleted")
    except FileNotFoundError:
        yield (-1, "❌ 文件已不存在，已跳过")
    except PermissionError:
        yield (-1, "❌ Permission denied")
    except Exception as e:
        yield (-1, f"❌ Error:{str(e)}")


def shred_single_file_system(file_path, passes=2, chunk_size=1024 * 1024):
    if not os.path.isfile(file_path):
        yield (0, "skip:not a file")
        return
    try:
        if os.path.getsize(file_path) == 0:
            os.remove(file_path)
            yield (100, "OK:empty removed")
            return
        proc = subprocess.Popen(
            ["shred", f"-n{passes}", "-u", "-z", "-v", file_path],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0, text=True)
        yield (0, f"Start shred pass={passes} (+zero pass)")
        while proc.poll() is None:
            line = proc.stderr.readline()
            if not line:
                continue
            m = PAT_PASS.search(line)
            if m:
                p_no, p_total = int(m.group(1)), int(m.group(2))
                yield (int(p_no / p_total * 100), f"Pass {p_no}/{p_total} writing")
        ret = proc.wait()
        proc.stderr.read()
        proc.stdout.read()
        if ret == 0:
            yield (100, "✅ File shredded & deleted")
        else:
            yield (-1, f"❌ shred exited code {ret}")
    except FileNotFoundError:
        yield (-1, "❌ shred 命令未找到，请 pkg install coreutils")
    except PermissionError:
        yield (-1, "❌ Permission denied")
    except Exception as e:
        yield (-1, f"❌ Error:{str(e)}")


def shred_single_file(file_path, passes=2, chunk_size=1024 * 1024):
    if USE_SYSTEM_SHRED:
        yield from shred_single_file_system(file_path, passes, chunk_size)
    else:
        yield from shred_single_file_python(file_path, passes, chunk_size)


def collect_all_files(target_path):
    """收集目标下全部文件；路径镂空（已不存在）时返回空列表而不是崩溃"""
    out = []
    if not target_path:
        return out
    try:
        p = Path(target_path)
        if not os.path.exists(target_path):
            return out
        if p.is_file():
            return [str(p)]
        if p.is_dir():
            for root, _, files in os.walk(p, onerror=lambda e: None):
                for fn in files:
                    fp = os.path.join(root, fn)
                    try:
                        if os.path.isfile(fp):
                            out.append(fp)
                    except OSError:
                        continue
    except OSError:
        pass
    return out


_unit_map = {"K": 1024, "M": 1024 * 1024, "G": 1024 ** 3}


def _parse_size_token(s):
    s = s.strip()
    if not s:
        return None
    m = PAT_SIZE_OLD.match(s)
    if not m:
        return None
    num, unit = m.groups()
    return abs(int(num)) * _unit_map[unit]


def parse_size_interval_spec(spec):
    m = PAT_SIZE_INTERVAL.match(spec.strip())
    if not m:
        return None
    a, b = m.groups()
    return (_parse_size_token(a) if a.strip() else None,
            _parse_size_token(b) if b.strip() else None)


def parse_mdate_spec(spec):
    m = PAT_MDATE.match(spec.strip())
    if not m:
        return None
    op, datestr = m.groups()
    op = op or "="
    try:
        return (op, datetime.strptime(datestr, "%Y-%m-%d").timestamp())
    except ValueError:
        return None


def parse_mtime_spec(spec):
    m = PAT_MTIME_OLD.match(spec.strip())
    if not m:
        return None
    raw = spec.strip()
    num = int(m.group(1))
    op = ">" if raw.startswith("+") else ("<" if raw.startswith("-") else "=")
    return (op, num)


def text_width(text):
    """字符串显示宽度（中日韩全角算 2 列）"""
    return sum(2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1 for ch in str(text))


def input_cursor(buf, cur):
    """规范化光标位置"""
    return max(0, min(cur, len(buf)))


def edit_buffer(buf, cur, key):
    """行编辑内核：返回 (buf, cur, handled)。
    handled=False 表示这个键不是编辑键，交给调用方（ENTER/UP/DOWN/ESC 等）。"""
    if key == "LEFT":
        return buf, max(0, cur - 1), True
    if key == "RIGHT":
        return buf, min(len(buf), cur + 1), True
    if key == "HOME":
        return buf, 0, True
    if key == "END":
        return buf, len(buf), True
    if key == "BACKSPACE":
        if cur <= 0:
            return buf, 0, True
        return buf[:cur - 1] + buf[cur:], cur - 1, True
    if key == "DELETE":
        return buf[:cur] + buf[cur + 1:], cur, True
    if key == "INS":
        return buf, cur, True
    if isinstance(key, str) and len(key) == 1 and ord(key) >= 32:
        return buf[:cur] + key + buf[cur:], cur + 1, True
    return buf, cur, False


def clip(text, maxcols):
    """按显示宽度裁剪，中文占 2 列，避免 addstr 越界报 ERR"""
    if maxcols <= 0:
        return ""
    out, cols = [], 0
    for ch in str(text):
        wch = 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
        if cols + wch > maxcols:
            break
        out.append(ch)
        cols += wch
    return "".join(out)


# ============ Shredder shell history（家目录持久化 + 内存）============
HISTORY_FILE = os.path.join(os.path.expanduser("~"), ".fileshredder_history")
HISTORY_MAX = 200


def load_history():
    """读取家目录历史文件；不存在/无权限/是目录时返回空列表，绝不抛异常"""
    try:
        with open(HISTORY_FILE, "r", encoding="utf-8", errors="ignore") as f:
            lines = f.read().splitlines()
    except (FileNotFoundError, IsADirectoryError):
        return []
    except OSError:
        return []
    out = []
    for raw in lines:
        cmd = raw.strip()
        if cmd and (not out or out[-1] != cmd):
            out.append(cmd)
    return out[-HISTORY_MAX:]


def save_history(entries):
    """原子写入家目录历史文件（先写 .tmp 再 replace），失败只返回 False"""
    try:
        tmp = HISTORY_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            for e in entries[-HISTORY_MAX:]:
                f.write(e.replace("\r", " ").replace("\n", " ") + "\n")
        os.replace(tmp, HISTORY_FILE)
        try:
            os.chmod(HISTORY_FILE, 0o600)
        except OSError:
            pass
        return True
    except OSError:
        return False


def append_history(entries, cmd):
    """追加一条命令：空命令跳过、连续重复跳过、超上限裁剪，并立即落盘"""
    cmd = (cmd or "").strip()
    if not cmd:
        return entries
    if entries and entries[-1] == cmd:
        return entries
    entries.append(cmd)
    if len(entries) > HISTORY_MAX:
        del entries[:-HISTORY_MAX]
    save_history(entries)
    return entries


# ============ Preferences（~/.fileshredder.json 持久化）============
PREFS_FILE = os.path.join(os.path.expanduser("~"), ".fileshredder.json")
DEFAULT_START_DIR = "/storage/emulated/0/Download/shred_test"
DEFAULT_PREFS = {
    "passes": 2,
    "use_system_shred": True,
    "default_dir": DEFAULT_START_DIR,
    # 启动目录策略：default / argv / cwd / last
    "start_mode": "last",
    "last_dir": "",
    # 文件夹显示选项
    "show_hidden": False,     # 显示隐藏的文件、文件夹或驱动器（. 开头）
    "hide_ext": False,        # 隐藏已知文件类型的扩展名（只影响显示，不影响粉碎/改名）
    "dirs_first": True,       # 目录排在文件前面
    "sort_key": "name",       # name / size / mtime / type
    "sort_reverse": False,    # 反向排序
    "show_size": False,       # 列表里显示大小列
    "show_mtime": False,      # 列表里显示修改时间列
    "show_perm": False,       # 列表里显示权限列
    "show_type": False,       # 列表里显示类型描述列（Excel 工作簿 / PNG 图片 …）
}

START_MODES = ("default", "argv", "cwd", "last")
SORT_KEYS = ("name", "size", "mtime", "type")
SORT_LABELS = {"name": "名称", "size": "大小", "mtime": "修改日期", "type": "类型"}

START_MODE_LABELS = {
    "default": "默认路径",
    "argv": "命令行指定",
    "cwd": "当前目录",
    "last": "上次运行目录",
}


def load_prefs():
    """读取偏好设置；文件缺失/损坏/类型不对时一律回落默认值，绝不抛异常"""
    data = dict(DEFAULT_PREFS)
    try:
        with open(PREFS_FILE, "r", encoding="utf-8") as f:
            raw = json.load(f)
    except (FileNotFoundError, IsADirectoryError, ValueError, OSError):
        return data
    if not isinstance(raw, dict):
        return data
    try:
        if isinstance(raw.get("passes"), int):
            data["passes"] = max(1, min(9, int(raw["passes"])))
    except (TypeError, ValueError):
        pass
    if isinstance(raw.get("use_system_shred"), bool):
        data["use_system_shred"] = raw["use_system_shred"]
    dd = raw.get("default_dir")
    if isinstance(dd, str) and dd.strip():
        data["default_dir"] = dd.strip()
    sm = raw.get("start_mode")
    if isinstance(sm, str) and sm.strip().lower() in START_MODES:
        data["start_mode"] = sm.strip().lower()
    ld = raw.get("last_dir")
    if isinstance(ld, str) and ld.strip():
        data["last_dir"] = ld.strip()
    for flag in ("show_hidden", "hide_ext", "dirs_first", "sort_reverse",
                 "show_size", "show_mtime", "show_perm", "show_type"):
        if isinstance(raw.get(flag), bool):
            data[flag] = raw[flag]
    sk = raw.get("sort_key")
    if isinstance(sk, str) and sk.lower() in SORT_KEYS:
        data["sort_key"] = sk.lower()
    return data


def save_prefs():
    """原子写入偏好文件（.tmp + replace），权限 600"""
    try:
        tmp = PREFS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(PREFS, f, ensure_ascii=False, indent=2)
        os.replace(tmp, PREFS_FILE)
        try:
            os.chmod(PREFS_FILE, 0o600)
        except OSError:
            pass
        return True
    except OSError:
        return False


PREFS = load_prefs()

# about:config 里能改的键（顺序即显示顺序）
CONFIG_KEYS = [
    ("passes",           "int",  "1-9，覆写遍数（越大越慢）"),
    ("use_system_shred", "bool", "true=系统 shred / false=内置 python"),
    ("default_dir",      "path", "默认起始目录（仅 default 策略使用）"),
    ("start_mode",       "enum", "default | argv | cwd | last"),
    ("last_dir",         "path", "上次运行目录（last 策略使用）"),
]

_CFG_BOOL_TRUE = {"true", "1", "yes", "on", "system", "sys", "shred"}
_CFG_BOOL_FALSE = {"false", "0", "no", "off", "python", "py", "builtin", "internal"}


def config_value_to_text(key, kind):
    """把当前值转成可编辑的文本（bool 用 true/false）"""
    v = PREFS.get(key)
    if kind == "bool":
        return "true" if bool(v) else "false"
    if v is None:
        return ""
    return str(v)


def parse_config_value(key, kind, raw):
    """校验并转换输入的文本 -> (ok, value 或 error message)

    · int  : 必须是 1-9 的整数
    · bool : true/false/1/0/yes/no/on/off/system/python 等
    · enum : 必须落在 START_MODES 里
    · path : 展开 ~ 后转绝对路径；default_dir 要求目录存在
    """
    raw = (raw or "").strip()
    if kind == "int":
        try:
            n = int(raw)
        except ValueError:
            return False, f"{key} 需要整数 1-9"
        if not 1 <= n <= 9:
            return False, f"{key} 必须在 1-9 之间"
        return True, n
    if kind == "bool":
        low = raw.lower()
        if low in _CFG_BOOL_TRUE:
            return True, True
        if low in _CFG_BOOL_FALSE:
            return True, False
        return False, f"{key} 需要 true/false（也接受 1/0、system/python）"
    if kind == "enum":
        low = raw.lower()
        if low in START_MODES:
            return True, low
        return False, f"{key} 只能是 " + " / ".join(START_MODES)
    # path
    if not raw:
        if key == "last_dir":
            return True, ""          # 允许清空（等于“未记录”）
        return False, f"{key} 不能为空"
    pth = os.path.abspath(os.path.expanduser(raw))
    if key == "default_dir" and not os.path.isdir(pth):
        return False, f"默认目录不存在或不是文件夹: {pth}"
    return True, pth


# ============ 启动路径（命令行参数入口）============
START_DIR = None       # 命令行传入的起始目录；None = 用默认 Downloads/shred_test
START_FILE = None      # 传入的是单个文件时：进入其所在目录并预勾选该文件


def search_hist_all(hist, query):
    """返回所有包含 query 的历史下标，新的在前"""
    q = (query or "").lower()
    return [i for i in range(len(hist) - 1, -1, -1) if q in hist[i].lower()]


def rev_search_hist(hist, query, start):
    """在历史里从 start 往前找包含 query 的项，返回下标或 None"""
    q = (query or "").lower()
    i = min(start, len(hist) - 1)
    while i >= 0:
        if q in hist[i].lower():
            return i
        i -= 1
    return None


def complete_path(arg, base_cwd):
    """Tab 路径补全 -> (新参数字符串或 None, [(显示文本, 完整参数)], 提示)

    支持相对路径 / 绝对路径 / ~ 开头；唯一命中且是目录时自动补 / 结尾。
    多命中时通过第 2 项返回全部候选，供菜单选择。
    """
    raw = arg or ""
    dirpart, prefix = os.path.split(raw)
    if os.path.isabs(os.path.expanduser(raw)):
        searchdir = os.path.expanduser(dirpart) or "/"
    else:
        searchdir = os.path.abspath(os.path.join(base_cwd, os.path.expanduser(dirpart))) \
            if dirpart else base_cwd
    try:
        names = os.listdir(searchdir)
    except OSError as e:
        return None, [], f"无法列目录 {searchdir}（{getattr(e, 'strerror', None) or e}）"

    if not prefix:
        cands = [n for n in names if not n.startswith(".")]
    else:
        cands = [n for n in names if n.startswith(prefix)]
    cands.sort(key=lambda x: x.lower())
    if not cands:
        return None, [], f"无匹配: {raw}"

    base = dirpart + "/" if dirpart else ""
    items = []
    for n in cands:
        isdir = os.path.isdir(os.path.join(searchdir, n))
        tail = "/" if isdir else ""
        items.append((n + tail, base + n + tail))

    if len(items) == 1:
        return items[0][1], items, f"补全 → {items[0][1]}"
    common = os.path.commonprefix(cands)
    newarg = base + common if len(common) > len(prefix) else None
    return newarg, items, f"{len(items)} 项候选"


def compute_pick_geo(title, items, sel, h, w):
    """菜单框布局 -> (top, left, boxw, shown, off)；渲染与点击命中共用"""
    labels = [it[0] for it in items] or [""]
    boxw = max(max(text_width(l) for l in labels),
               text_width(title) + 9,      # 给 "  共N项" 留位置
               16) + 6
    boxw = max(min(boxw, w - 2), 20)
    shown = min(len(items), max(3, h - 9))
    top = max(2, (h - (shown + 5)) // 2)
    left = max(0, (w - boxw) // 2)
    off = 0
    if sel >= shown:
        off = sel - shown + 1
    if sel < off:
        off = sel
    return top, left, boxw, shown, off


# ============ 文件管理器操作：复制 / 移动 / 搜索 / 属性 ============
FIND_LIMIT = 800


def human_size(num):
    """字节数 -> 人类可读（1024 进制）"""
    try:
        n = float(num)
    except (TypeError, ValueError):
        return "?"
    if n < 0:
        return "?"
    if n < 1024:
        return f"{int(n)} B"
    for unit in ("KB", "MB", "GB", "TB", "PB"):
        n /= 1024.0
        if n < 1024 or unit == "PB":
            return f"{n:.1f} {unit}"
    return f"{n:.1f} PB"


def unique_target(dirpath, name):
    """dest 里同名冲突时生成 “名字 (1).ext”，返回可用路径或 None"""
    target = os.path.join(dirpath, name)
    if not os.path.lexists(target):
        return target
    stem, ext = os.path.splitext(name)
    for i in range(1, 1000):
        cand = os.path.join(dirpath, f"{stem} ({i}){ext}")
        if not os.path.lexists(cand):
            return cand
    return None


def copy_path(src, dest_dir):
    """把单个文件/目录复制进 dest_dir，返回 (目标路径, 错误文本)"""
    name = os.path.basename(src.rstrip("/")) or "item"
    target = unique_target(dest_dir, name)
    if target is None:
        return None, f"{name}: 同名副本过多"
    try:
        if os.path.islink(src):
            os.symlink(os.readlink(src), target)
        elif os.path.isdir(src):
            shutil.copytree(src, target, symlinks=True)
        else:
            shutil.copy2(src, target)
    except PermissionError:
        return None, f"{name}: 无权限"
    except shutil.Error as e:
        return None, f"{name}: 部分文件复制失败（{len(e.args[0]) if e.args else 0} 项）"
    except OSError as e:
        return None, f"{name}: {getattr(e, 'strerror', None) or e}"
    return target, ""


XFER_FILE_LIMIT = 1500
XFER_BYTE_LIMIT = 20 * 1024 * 1024   # 20 MB


class TransferCancelled(Exception):
    pass


def transfer_precheck(paths):
    """复制/移动前的快速预检：只数文件/字节，超过阈值就停，返回 (big, files, bytes)

    阈值是「文件数 > 1500」或「总大小 > 20 MB」。超过任意一条就弹传输窗口；
    没超过就走原来的同步 copy/move，不打扰。
    """
    n = 0
    b = 0
    for pth in paths:
        try:
            st = os.stat(pth, follow_symlinks=False)
        except OSError:
            continue
        if stat.S_ISDIR(st.st_mode) and not os.path.islink(pth):
            for base, dirs, names in os.walk(pth, followlinks=False):
                dirs[:] = [d for d in dirs
                           if not os.path.islink(os.path.join(base, d))]
                for nm in names:
                    fp = os.path.join(base, nm)
                    try:
                        n += 1
                        b += os.path.getsize(fp)
                    except OSError:
                        n += 1
                    if n > XFER_FILE_LIMIT or b > XFER_BYTE_LIMIT:
                        return True, n, b
        else:
            n += 1
            b += getattr(st, "st_size", 0) or 0
            if n > XFER_FILE_LIMIT or b > XFER_BYTE_LIMIT:
                return True, n, b
    return False, n, b


def _xfer_scan(job):
    """后台扫描：统计文件数/总字节，边扫边写 job 给界面看"""
    n = b = 0
    for pth in job["paths"]:
        _xfer_wait(job)
        if job["cancel"]:
            return
        try:
            st = os.stat(pth, follow_symlinks=False)
        except OSError:
            continue
        if stat.S_ISDIR(st.st_mode) and not os.path.islink(pth):
            for base, dirs, names in os.walk(pth, followlinks=False):
                if job["cancel"]:
                    return
                dirs[:] = [d for d in dirs
                           if not os.path.islink(os.path.join(base, d))]
                for nm in names:
                    _xfer_wait(job)
                    if job["cancel"]:
                        return
                    fp = os.path.join(base, nm)
                    try:
                        sz = os.path.getsize(fp)
                    except OSError:
                        sz = 0
                    n += 1
                    b += sz
                    job["scan_files"] = n
                    job["scan_bytes"] = b
                    job["current"] = fp
                    if n % 200 == 0:
                        job["painted"] = time.time()
        else:
            n += 1
            b += getattr(st, "st_size", 0) or 0
            job["scan_files"] = n
            job["scan_bytes"] = b
            job["current"] = pth
    job["total_files"] = n
    job["total_bytes"] = b


def _xfer_wait(job):
    while job.get("paused") and not job["cancel"]:
        time.sleep(0.1)
    if job["cancel"]:
        raise TransferCancelled()


def xfer_animation(kind, pct, width):
    """传输窗口里的单行动画：复制=两个文件分开；移动=一个文件滑到另一边"""
    width = max(10, int(width))
    pct = max(0.0, min(1.0, float(pct or 0.0)))
    if kind == "move":
        left, right = "[源]", "[目标]"
        track = max(6, width - len(left) - len(right) - 2)
        pos = int((track - 1) * pct)
        body = "·" * pos + "▤" + "·" * (track - pos - 1)
        return f"{left} {body} {right}"
    left, right = "[源]", "[副本]"
    track = max(8, width - len(left) - len(right) - 2)
    mid = (track - 1) // 2
    sep = int(mid * pct)
    lo, hi = mid - sep, mid + sep
    cells = ["·"] * track
    cells[lo] = "▤"
    cells[hi] = "▤"
    return f"{left} {''.join(cells)} {right}"


def xfer_button_boxes(bx, by, bw, phase, paused, kind):
    """传输窗口鼠标按钮命中框：主按钮行 + 底部方块按钮行"""
    boxes = []
    pause_label = "[▶ 继续]" if paused else "[|| 暂停]"
    labels = [(pause_label, "pause"), ("[× 取消]", "cancel"),
              ("[最小化窗口（继续操作文件系统）]", "minimize")]
    x = bx + 2
    for lab, act in labels:
        boxes.append((x, x + text_width(lab) - 1, by + 3, act))
        x += text_width(lab) + 3
    x = bx + 2
    for lab, act in [(f"[{kind}]", None), ("[||]", "pause"),
                     ("[×]", "cancel"), ("[▁]", "minimize")]:
        if act:
            boxes.append((x, x + text_width(lab) - 1, by + 16, act))
        x += text_width(lab) + 3
    return boxes


def _xfer_tick(job):
    """每 0.5 秒刷新一次速度和 ETA，避免每读一块都算"""
    now = time.time()
    if now - job["_sp_t"] < 0.5:
        return
    db = job["done_bytes"] - job["_sp_b"]
    job["speed"] = db / max(0.001, now - job["_sp_t"])
    job["_sp_b"] = job["done_bytes"]
    job["_sp_t"] = now
    left = max(0, job.get("total_bytes", 0) - job["done_bytes"])
    job["eta"] = int(left / job["speed"]) if job["speed"] > 1 else 0


def _xfer_copy_file(src, dst, job):
    job["current"] = src
    try:
        with open(src, "rb") as rf, open(dst, "wb") as wf:
            while True:
                _xfer_wait(job)
                data = rf.read(262144)
                if not data:
                    break
                wf.write(data)
                job["done_bytes"] += len(data)
                _xfer_tick(job)
        try:
            shutil.copystat(src, dst)
        except OSError:
            pass
    except TransferCancelled:
        try:
            os.unlink(dst)
        except OSError:
            pass
        raise
    except OSError as e:
        job["errors"].append(f"{os.path.basename(src)}: {getattr(e, 'strerror', None) or e}")
        try:
            os.unlink(dst)
        except OSError:
            pass
        return False
    job["done_files"] += 1
    return True


def _xfer_copy_tree(src, dst, job):
    def _walk_err(e):
        job["errors"].append(f"{getattr(e, 'filename', '')}: {getattr(e, 'strerror', None) or e}")

    for base, dirs, names in os.walk(src, topdown=True, followlinks=False,
                                    onerror=_walk_err):
        _xfer_wait(job)
        rel = os.path.relpath(base, src)
        db = dst if rel == "." else os.path.join(dst, rel)
        try:
            os.makedirs(db, exist_ok=True)
        except OSError as e:
            job["errors"].append(f"{rel}: {getattr(e, 'strerror', None) or e}")
            continue
        # 目录里的符号链接目录：当文件复制，不递归
        for d in list(dirs):
            sp = os.path.join(base, d)
            if os.path.islink(sp):
                dp = os.path.join(db, d)
                try:
                    if os.path.lexists(dp):
                        os.unlink(dp)
                    os.symlink(os.readlink(sp), dp)
                    job["done_files"] += 1
                    if job["kind"] == "move":
                        os.unlink(sp)
                except OSError as e:
                    job["errors"].append(f"{d}: {getattr(e, 'strerror', None) or e}")
                dirs.remove(d)
        for nm in names:
            _xfer_wait(job)
            sp = os.path.join(base, nm)
            dp = os.path.join(db, nm)
            if os.path.islink(sp):
                try:
                    os.symlink(os.readlink(sp), dp)
                    job["done_files"] += 1
                    job["done_bytes"] += 0
                    if job["kind"] == "move":
                        os.unlink(sp)
                except OSError as e:
                    job["errors"].append(f"{nm}: {getattr(e, 'strerror', None) or e}")
                continue
            if not os.path.isfile(sp):
                continue
            ok = _xfer_copy_file(sp, dp, job)
            if ok and job["kind"] == "move":
                try:
                    os.unlink(sp)
                except OSError:
                    pass
            if job["cancel"]:
                raise TransferCancelled()


def _xfer_do(job):
    for src in job["paths"]:
        _xfer_wait(job)
        if not os.path.lexists(src):
            job["errors"].append(f"{os.path.basename(src)}: 源已不存在")
            continue
        name = os.path.basename(src.rstrip("/")) or "item"
        target = unique_target(job["dest"], name)
        if target is None:
            job["errors"].append(f"{name}: 同名副本过多")
            continue
        if os.path.islink(src):
            try:
                os.symlink(os.readlink(src), target)
                job["done_files"] += 1
                if job["kind"] == "move":
                    os.unlink(src)
            except OSError as e:
                job["errors"].append(f"{name}: {getattr(e, 'strerror', None) or e}")
        elif os.path.isdir(src):
            try:
                os.makedirs(target, exist_ok=True)
            except OSError as e:
                job["errors"].append(f"{name}: {getattr(e, 'strerror', None) or e}")
                continue
            err0 = len(job["errors"])
            _xfer_copy_tree(src, target, job)
            if job["kind"] == "move" and len(job["errors"]) == err0:
                try:
                    shutil.rmtree(src, ignore_errors=True)
                except OSError:
                    pass
        elif os.path.isfile(src):
            ok = _xfer_copy_file(src, target, job)
            if ok and job["kind"] == "move":
                try:
                    os.unlink(src)
                except OSError:
                    pass


def transfer_worker(job):
    try:
        job["phase"] = "scan"
        job["started"] = time.time()
        _xfer_scan(job)
        if job["cancel"]:
            job["phase"] = "cancelled"
            job["msg"] = "已取消（扫描阶段）"
            return
        job["phase"] = "run"
        job["run_t0"] = time.time()
        job["_sp_t"] = job["run_t0"]
        job["_sp_b"] = 0
        _xfer_do(job)
        if job["cancel"]:
            job["phase"] = "cancelled"
            job["msg"] = "已取消（已完成的部分保留）"
        else:
            job["phase"] = "done"
            job["msg"] = (f"✅ 已{'移动' if job['kind'] == 'move' else '复制'} "
                          f"{job['done_files']} 个文件 / {human_size(job['done_bytes'])}")
    except TransferCancelled:
        job["phase"] = "cancelled"
        job["msg"] = "已取消（已完成的部分保留）"
    except Exception as e:
        job["phase"] = "error"
        job["msg"] = f"出错: {e}"
    finally:
        job["active"] = False
        job["end_t"] = time.time()
        if job.get("run_t0") and job["done_bytes"] and job["speed"] <= 0:
            job["speed"] = job["done_bytes"] / max(0.01, job["end_t"] - job["run_t0"])
            job["eta"] = 0
        if job["errors"] and job["phase"] in ("done", "cancelled"):
            job["msg"] += f"；{len(job['errors'])} 项失败"


def move_path(src, dest_dir):
    """把单个文件/目录移动到 dest_dir，返回 (目标路径, 错误文本)"""
    name = os.path.basename(src.rstrip("/")) or "item"
    target = unique_target(dest_dir, name)
    if target is None:
        return None, f"{name}: 同名副本过多"
    try:
        shutil.move(src, target)
    except PermissionError:
        return None, f"{name}: 无权限"
    except shutil.Error as e:
        return None, f"{name}: 移动失败（跨设备/权限）"
    except OSError as e:
        return None, f"{name}: {getattr(e, 'strerror', None) or e}"
    return target, ""


FIND_SCOPES = ("名称", "名称+路径", "文件内容")
FIND_CONTENT_MAXSIZE = 2 * 1024 * 1024   # 内容搜索只读 <= 2MB 的文件
FIND_CONTENT_MAXFILES = 2000             # 内容搜索最多读这么多个文件


def folder_find(root, query, limit=FIND_LIMIT, scope="名称", include_hidden=True):
    """在当前文件夹内全方位搜索 -> (hits, scanned, truncated)

    scope: 名称 / 名称+路径 / 文件内容
    名称 支持 * ? [] 通配（不带通配符时按子串匹配，忽略大小写）
    """
    q = (query or "").strip()
    if not q:
        return [], 0, False
    needle = q.lower()
    use_glob = scope != "文件内容" and any(ch in q for ch in "*?[")
    pat = re.compile(fnmatch.translate(q), re.IGNORECASE) if use_glob else None
    content_scope = (scope == "文件内容")
    hits, scanned, truncated, files_read = [], 0, False, 0
    for base, dirs, files in os.walk(root):
        if not include_hidden:
            dirs[:] = [d for d in dirs if not d.startswith(".")]
        dirs.sort(key=str.lower)
        for nm in dirs + files:
            scanned += 1
            full = os.path.join(base, nm)
            is_dir = nm in dirs
            matched = False
            if content_scope:
                if not is_dir and files_read < FIND_CONTENT_MAXFILES:
                    files_read += 1
                    try:
                        if 0 < os.path.getsize(full) <= FIND_CONTENT_MAXSIZE:
                            with open(full, "rb") as f:
                                blob = f.read().decode("utf-8", "ignore")
                            matched = needle in blob.lower()
                    except (OSError, UnicodeError):
                        matched = False
            elif pat is not None:
                matched = bool(pat.search(nm))
            else:
                matched = needle in nm.lower()
            if not matched and scope == "名称+路径":
                try:
                    rel = os.path.relpath(full, root).lower()
                except ValueError:
                    rel = full.lower()
                # 相对路径、绝对路径、以及"上级目录/名字"三种写法都认
                matched = (needle in rel or needle in full.lower()
                           or needle in os.path.basename(base).lower() + "/" + nm.lower())
            if matched:
                hits.append({"path": full, "name": nm, "is_dir": is_dir})
            if len(hits) >= limit:
                return hits, scanned, True
    return hits, scanned, truncated


def fmt_time(ts):
    try:
        return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")
    except (OSError, OverflowError, ValueError):
        return "-"


def perm_text(st):
    """-rwxr-xr-x (0755)"""
    import stat as _stat
    return f"{_stat.filemode(st.st_mode)} ({oct(st.st_mode & 0o777)[2:]})"


def dir_usage(path, limit=300000):
    """目录递归大小与条目数（受条目上限保护），返回 (bytes, items)"""
    total, items = 0, 0
    for base, dirs, files in os.walk(path):
        for nm in dirs + files:
            items += 1
            try:
                total += os.lstat(os.path.join(base, nm)).st_size
            except OSError:
                pass
            if items >= limit:
                return total, items
    return total, items


# ============ 打开方式（Open With）候选程序 ============
# (标签, 需要哪个可执行文件, argv 前缀, 适用后缀元组或 None=全部)
OPEN_WITH_CANDIDATES = [
    ("文本查看（less）",            "less",   ["less", "-R"],   None),
    ("编辑（nano）",                "nano",   ["nano", "-w"],   None),
    ("编辑（nvim）",                "nvim",   ["nvim"],         None),
    ("编辑（vim）",                 "vim",    ["vim"],          None),
    ("逐页查看（more）",            "more",   ["more"],         None),
    ("播放（mpv）",                 "mpv",    ["mpv"],          (".mp3", ".mp4", ".m4a", ".flac", ".wav", ".ogg", ".mkv", ".webm", ".avi")),
    ("查看图片（termux-open）",     "termux-open", ["termux-open"], (".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp")),
    ("Python 运行",                 "python3", ["python3"],     (".py",)),
    ("Shell 执行",                  "sh",     ["sh"],           (".sh",)),
    ("列出压缩包内容（tar -tvf）",  "tar",    ["tar", "-tvf"],  (".tar", ".tgz", ".tar.gz", ".gz", ".bz2", ".xz")),
    ("十六进制查看（xxd）",         "xxd",    ["xxd"],          None),
    ("音频播放（play-audio）",      "play-audio", ["play-audio"], (".mp3", ".wav", ".m4a", ".ogg")),
    ("用系统应用打开（am start）",  "am",     ["am", "start", "-a", "android.intent.action.VIEW", "-d"], None),
]


def browse_entries(path, show_hidden=False):
    """文件管理器式目录列表：目录在前、文件在后 -> [(name, full, is_dir, is_exec)]"""
    dirs, files = [], []
    try:
        names = os.listdir(path)
    except OSError:
        return [], "目录读不了（权限不足或已不存在）"
    for nm in names:
        if not show_hidden and nm.startswith("."):
            continue
        full = os.path.join(path, nm)
        try:
            if os.path.isdir(full):
                dirs.append((nm, full, True, True))
            else:
                is_exec = os.path.isfile(full) and os.access(full, os.X_OK)
                files.append((nm, full, False, bool(is_exec)))
        except OSError:
            continue
    dirs.sort(key=lambda t: t[0].lower())
    files.sort(key=lambda t: t[0].lower())
    return dirs + files, ""


PROG_LIST_CACHE = []


def system_programs(refresh=False):
    """扫描 PATH（含 Termux 的 $PREFIX/bin）里的可执行文件 -> [(名字, 绝对路径)]"""
    global PROG_LIST_CACHE
    if PROG_LIST_CACHE and not refresh:
        return PROG_LIST_CACHE
    dirs = [d for d in os.environ.get("PATH", "").split(os.pathsep) if d]
    prefix = os.environ.get("PREFIX")
    if prefix:
        pb = os.path.join(prefix, "bin")
        if pb not in dirs:
            dirs.insert(0, pb)
    for extra in ("/data/data/com.termux/files/usr/bin",
                  "/usr/local/bin", "/usr/bin", "/bin"):
        if extra not in dirs and os.path.isdir(extra):
            dirs.append(extra)
    seen, out = set(), []
    for d in dirs:
        try:
            names = os.listdir(d)
        except OSError:
            continue
        for nm in names:
            if nm in seen or nm.startswith("."):
                continue
            full = os.path.join(d, nm)
            try:
                if os.path.isfile(full) and os.access(full, os.X_OK):
                    seen.add(nm)
                    out.append((nm, full))
            except OSError:
                continue
    out.sort(key=lambda t: t[0].lower())
    PROG_LIST_CACHE = out
    return out


ASSOC_PATH = os.path.expanduser("~/.fileshredder_assoc.json")


def assoc_load():
    try:
        with open(ASSOC_PATH, "r", encoding="utf-8") as f0:
            d = json.load(f0)
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def assoc_save(d):
    try:
        tmp = ASSOC_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f0:
            json.dump(d, f0, ensure_ascii=False, indent=2)
        os.replace(tmp, ASSOC_PATH)
        return ""
    except OSError as e:
        return str(e)


def assoc_ext_of(path):
    base = os.path.basename(path.rstrip("/"))
    return os.path.splitext(base)[1].lower()


def open_with_choices(paths):
    """按文件类型 + Termux 实际装了哪些程序，生成「打开方式」候选列表"""
    path = paths[0] if paths else ""
    base = os.path.basename(path.rstrip("/")) or path
    is_dir = os.path.isdir(path)
    _, ext = os.path.splitext(base)
    low_name = base.lower()
    choices = []
    # 第一条永远是"系统默认"
    if shutil.which("termux-open"):
        choices.append(("系统默认（termux-open）", ["termux-open", path], False))
    elif shutil.which("xdg-open"):
        choices.append(("系统默认（xdg-open）", ["xdg-open", path], False))
    if is_dir:
        choices.append(("看目录内容（ls -l）", ["ls", "-l", "--color=always", path], True))
        return choices, ext
    for label, need, argv, exts in OPEN_WITH_CANDIDATES:
        if exts is not None:
            if not any(low_name.endswith(e) for e in exts):
                continue
        if not shutil.which(need):
            continue
        detach = need in ("termux-open", "xdg-open", "am")
        choices.append((label, list(argv) + [path], not detach))
    # 已设关联的文件类型：置顶
    if ext:
        a0 = assoc_load().get(ext)
        if a0 and a0.get("argv"):
            nm = os.path.basename(a0["argv"][0])
            choices.insert(0, (f"★ 关联: {nm}（{ext}，A 可改）",
                               list(a0["argv"]) + [path],
                               bool(a0.get("wait", True))))
    if not choices:
        choices.append(("（没有可用的程序，先 pkg install nano）", None, False))
    choices.append(("其他…（搜索本机程序）", None, "browse"))
    choices.append(("在我的 Linux 上查找软件…（手动选二进制）", None, "browse_bin"))
    return choices, ext


class _SwStop(Exception):
    """擦除线程收到 ESC → 抛这个跳出"""


ICON_W = 6
FILE_ICON_EXACT = {
    ".sesx": "[Au]",                       # Adobe Audition 会话
    ".prproj": "[Pr]",                     # Premiere 工程
    ".psd": "[Ps]", ".psb": "[Ps]",        # Photoshop
    ".indd": "[Idd]", ".indb": "[Idb]",    # InDesign 文档 / 书籍
    ".ai": "[Ai]",                         # Illustrator
    ".fla": "[Fl]",                        # Flash Professional 源文件
    ".docx": "[docx]", ".doc": "[doc]",
    ".pptx": "[pptx]", ".ppt": "[ppt]",
    ".pdf": " ",        # 占位：真图标是下面叠画的 Adobe 红三角「A」
    ".vcf": "👤",                          # 联系人名片
}
FILE_ICON_VIDEO = (".mp4", ".mkv", ".avi", ".mov", ".webm", ".flv", ".wmv",
                   ".m4v", ".mpg", ".mpeg", ".ts", ".3gp", ".rmvb")
FILE_ICON_IMAGE = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".tif",
                   ".tiff", ".heic", ".svg", ".ico", ".raw")
FILE_ICON_AUDIO = (".mp3", ".wav", ".flac", ".m4a", ".ogg", ".aac", ".opus",
                   ".wma", ".amr", ".mid", ".midi", ".ape")

AUDIO_EXTS = FILE_ICON_AUDIO
ID3_GENRES = ("Blues","Classic Rock","Country","Dance","Disco","Funk","Grunge",
              "Hip-Hop","Jazz","Metal","New Age","Oldies","Other","Pop","R&B",
              "Rock","Techno","Industrial","Alternative","Ska","Death Metal",
              "Punk","Christian Rock","Botany","Christian Rap","Pop/Funk","Jungle",
              "Native American","Cabaret","New Wave","Psychedelic","Rave",
              "Showtunes","Trailer","Lo-Fi","Tribal","Acid Punk","Acid Jazz",
              "Polka","Retro","Musical","Rock & Roll","Hard Rock","Folk",
              "Folk-Rock","National Folk","Swing","Fast Fusion","Bebop","Latin",
              "Revival","Celtic","Bluegrass","Avantgarde","Gothic Rock",
              "Progressive Rock","Psychedelic Rock","Symphonic Rock","Slow Rock",
              "Big Band","Chorus","Easy Listening","Acoustic","Humour","Speech",
              "Chanson","Opera","Chamber Music","Sonata","Symphony","Booty Bass",
              "Primus","Porn Groove","Satire","Slow Jam","Club","Tango","Samba",
              "Folklore","Ballad","Power Ballad","Rhythmic Soul","Freestyle",
              "Duet","Punk Rock","Drum Solo","A Cappella","Euro-House","Dance Hall")


def is_audio_name(name):
    return str(name).lower().rsplit(".", 1)[-1] in [e.lstrip(".") for e in AUDIO_EXTS]


def _id3_text(raw, enc):
    if not raw:
        return ""
    try:
        if enc == 1:
            txt = bytes(raw).decode("utf-16", "replace")
        elif enc == 2:
            txt = bytes(raw).decode("utf-16-be", "replace")
        elif enc == 3:
            txt = bytes(raw).decode("utf-8", "replace")
        else:
            txt = bytes(raw).decode("latin-1", "replace")
    except Exception:
        try:
            txt = bytes(raw).decode("utf-8", "replace")
        except Exception:
            return ""
    return txt.replace("\x00", "").strip()


def _id3_pic(frame):
    if not frame:
        return b""
    enc = frame[0]
    p = 1
    z = frame.find(b"\x00", p)
    if z < 0:
        return b""
    mime = frame[p:z].decode("latin-1", "replace").lower()
    p = z + 1
    # picture type + description
    if p >= len(frame):
        return b""
    p += 1
    z = frame.find(b"\x00", p)
    if z < 0:
        return b""
    p = z + 1
    # v2.2 PIC has a 3-byte image format before type, not handled here
    data = frame[p:]
    if not data:
        return b""
    if mime in ("image/jpeg", "image/jpg", "image/png", "image/webp",
                "image/gif", "image/bmp"):
        return data
    # Some taggers write "JPG"/"PNG" in MIME
    head = data[:8]
    if head.startswith(b"\xff\xd8") or head.startswith(b"\x89PNG") or head.startswith(b"GIF8"):
        return data
    return b""


def id3_metadata(data):
    tags = {"title": "", "artist": "", "album": "", "year": "", "genre": "",
            "comment": "", "track": "", "length": "", "tagkind": ""}
    art = b""
    if data[:3] != b"ID3" or len(data) < 10:
        return tags, art
    tags["tagkind"] = f"ID3v2.{data[3]}"
    ver = data[3]
    flags = data[5]
    size = 0
    for b in data[6:10]:
        size = (size << 7) | (b & 0x7F)
    p = 10
    end = min(len(data), 10 + size)
    ids3 = {"TT2": "title", "TP1": "artist", "TAL": "album", "TYE": "year",
            "TCO": "genre", "COM": "comment", "TRK": "track", "TLE": "length"}
    ids4 = {"TIT2": "title", "TPE1": "artist", "TALB": "album", "TYER": "year",
            "TDAT": "date", "TCON": "genre", "COMM": "comment",
            "TRCK": "track", "TLEN": "length"}
    while p < end:
        if ver == 2:
            fid = data[p:p+3].decode("latin-1", "replace")
            if len(fid) < 3:
                break
            ln = int.from_bytes(data[p+3:p+6], "big")
            hdr = 6
        else:
            fid = data[p:p+4].decode("latin-1", "replace")
            if not fid.strip("\x00") or len(fid) < 4:
                break
            if ver == 4:
                ln = 0
                for b in data[p+4:p+8]:
                    ln = (ln << 7) | (b & 0x7F)
            else:
                ln = int.from_bytes(data[p+4:p+8], "big")
            hdr = 10
        if ln <= 0 or p + hdr + ln > end:
            break
        fd = data[p+hdr:p+hdr+ln]
        p += hdr + ln
        if ver == 2:
            key = ids3.get(fid)
            if key and fd:
                tags[key] = _id3_text(fd[1:], fd[0])
            if fid == "PIC":
                art = art or _id3_pic(fd)
            continue
        if fid == "APIC":
            art = art or _id3_pic(fd)
            continue
        key = ids4.get(fid)
        if key and fd:
            if key == "comment":
                # COMM = encoding + language + short desc + text
                enc = fd[0]
                rest = fd[4:]
                z = rest.find(b"\x00")
                if z >= 0:
                    tags[key] = _id3_text(rest[z+1:], enc)
            else:
                tags[key] = _id3_text(fd[1:], fd[0])
    # ID3v1 fallback (last 128 bytes)
    if len(data) >= 128 and data[-128:-125] == b"TAG":
        tail = data[-128:]
        def _v1(x, y):
            return tail[x:y].decode("latin-1", "replace").strip("\x00 ")
        if not tags["title"]: tags["title"] = _v1(3, 33)
        if not tags["artist"]: tags["artist"] = _v1(33, 63)
        if not tags["album"]: tags["album"] = _v1(63, 93)
        if not tags["year"]: tags["year"] = _v1(93, 97)
        if not tags["comment"]: tags["comment"] = _v1(97, 127)
        if not tags["genre"]:
            gi = tail[127]
            if gi < len(ID3_GENRES):
                tags["genre"] = ID3_GENRES[gi]
    return tags, art


def _flac_metadata(data):
    tags = {"title": "", "artist": "", "album": "", "year": "", "genre": "",
            "comment": "", "track": "", "length": "", "tagkind": "FLAC Vorbis"}
    art = b""
    if data[:4] != b"fLaC" or len(data) < 8:
        return tags, art
    p = 4
    while p + 4 <= len(data):
        h = data[p]
        last = bool(h & 0x80)
        typ = h & 0x7F
        ln = int.from_bytes(data[p+1:p+4], "big")
        p += 4
        if p + ln > len(data):
            break
        b = data[p:p+ln]
        p += ln
        if typ == 4:  # VORBIS_COMMENT
            q = 0
            if q + 4 > len(b):
                continue
            q += 4 + int.from_bytes(b[q:q+4], "little")
            if q + 4 > len(b):
                continue
            n = int.from_bytes(b[q:q+4], "little"); q += 4
            kmap = {"TITLE": "title", "ARTIST": "artist", "ALBUM": "album",
                    "DATE": "year", "YEAR": "year", "GENRE": "genre",
                    "COMMENT": "comment", "TRACKNUMBER": "track",
                    "TRACK": "track"}
            for _ in range(min(n, 4096)):
                if q + 4 > len(b):
                    break
                l = int.from_bytes(b[q:q+4], "little"); q += 4
                if q + l > len(b):
                    break
                line = b[q:q+l].decode("utf-8", "replace"); q += l
                if "=" in line:
                    k, v = line.split("=", 1)
                    key = kmap.get(k.upper())
                    if key and not tags[key]:
                        tags[key] = v.strip()
        elif typ == 6:  # PICTURE
            q = 4
            if q + 4 > len(b):
                continue
            mime = b[q:q+int.from_bytes(b[q:q+4], "big")].decode("latin-1", "replace")
            q += 4 + len(mime)
            if q + 4 > len(b):
                continue
            desc_len = int.from_bytes(b[q:q+4], "big"); q += 4 + desc_len
            q += 16  # width,height,depth,colors
            if q + 4 > len(b):
                continue
            dl = int.from_bytes(b[q:q+4], "big"); q += 4
            if q + dl <= len(b) and dl > 0:
                art = art or b[q:q+dl]
    return tags, art


def audio_metadata(data, name):
    low = str(name).lower()
    if data[:3] == b"ID3":
        tags, art = id3_metadata(data)
    elif low.endswith(".flac") or data[:4] == b"fLaC":
        tags, art = _flac_metadata(data)
    else:
        tags, art = id3_metadata(data)
    if not tags.get("title"):
        tags["title"] = os.path.splitext(os.path.basename(str(name)))[0]
    tags["format"] = (low.rsplit(".", 1)[-1] if "." in low else "audio").upper()
    if not tags.get("tagkind"):
        tags["tagkind"] = "无 ID3（用文件名作标题）"
    return tags, art


def audio_probe(path, tags=None):
    """ffprobe 读时长/标签；没有 ffprobe 时 WAV 用标准库兜底。"""
    tags = tags or {}
    duration = 0.0
    if shutil.which("ffprobe"):
        try:
            out = subprocess.run(
                ["ffprobe", "-v", "error", "-show_entries",
                 "format=duration:format_tags", "-of", "json", path],
                capture_output=True, text=True, timeout=4).stdout
            j = json.loads(out or "{}")
            fmt = j.get("format") or {}
            try:
                duration = float(fmt.get("duration") or 0)
            except Exception:
                duration = 0.0
            for k, v in (fmt.get("tags") or {}).items():
                key = str(k).lower()
                kmap = {"title": "title", "artist": "artist", "album": "album",
                        "date": "year", "year": "year", "genre": "genre",
                        "comment": "comment", "track": "track",
                        "tracknumber": "track"}
                kk = kmap.get(key)
                if kk and v and not tags.get(kk):
                    tags[kk] = str(v)
        except Exception:
            pass
    if not duration and str(path).lower().endswith(".wav"):
        try:
            import wave
            with wave.open(path, "rb") as w:
                duration = w.getnframes() / max(1, w.getframerate())
        except Exception:
            pass
    if not tags.get("title"):
        tags["title"] = os.path.splitext(os.path.basename(path))[0]
    tags["format"] = str(tags.get("format") or
                         os.path.splitext(path)[1].lstrip(".").upper() or "AUDIO")
    return duration, tags


def album_art_cells(art, cols, rows):
    """ID3/FLAC 封面 -> ▀ 字符块。返回 [(char, top_rgb, bottom_rgb)]，失败 None。"""
    if not art or cols < 2 or rows < 2:
        return None
    try:
        from PIL import Image, ImageOps
    except Exception:
        return None
    try:
        im = Image.open(io.BytesIO(art)).convert("RGB")
        im = ImageOps.fit(im, (cols, rows * 2), Image.LANCZOS)
        px = im.load()
        out = []
        for y in range(rows):
            for x in range(cols):
                r1, g1, b1 = px[x, y * 2]
                r2, g2, b2 = px[x, y * 2 + 1]
                out.append(("▀", (r1, g1, b1), (r2, g2, b2)))
        return out
    except Exception:
        return None
FILE_ICON_ARCH = (".zip", ".rar", ".7z", ".tar", ".gz", ".tgz", ".bz2", ".xz",
                  ".zst", ".iso", ".cab", ".lzh")
FILE_ICON_SHEET = (".xls", ".xlsx", ".csv", ".ods", ".tsv")
FILE_ICON_HTML = (".html", ".htm", ".xhtml", ".shtml")
FILE_ICON_DLL = (".dll", ".ocx")
FILE_ICON_MD = (".md", ".markdown", ".mdown", ".mkd", ".mkdn")
FILE_ICON_JAVA = (".jar", ".war", ".ear")
FILE_ICON_CODE = (".py", ".pyw", ".pyi", ".sh", ".bash", ".zsh", ".fish",
                  ".js", ".mjs", ".cjs", ".jsx", ".ts", ".tsx",
                  ".c", ".h", ".cc", ".cpp", ".cxx", ".hpp", ".hh",
                  ".rs", ".go", ".java", ".kt", ".kts", ".rb", ".php",
                  ".pl", ".pm", ".lua", ".swift", ".cs", ".scala",
                  ".sql", ".vim", ".el", ".bat", ".cmd", ".ps1", ".awk")
FILE_ICON_ELSE = "📄"


def file_icon(name, is_dir=False, is_parent=False):
    """按扩展名给图标：Adobe 系列走 [Au]/[Pr]… 文本标签，其余走符号"""
    if is_parent:
        return "⬆"
    if is_dir:
        return "📁"
    low = name.lower()
    ext = os.path.splitext(low)[1]
    if ext in FILE_ICON_EXACT:
        return FILE_ICON_EXACT[ext]
    if ext in FILE_ICON_HTML:
        return "🌐"
    if ext in FILE_ICON_JAVA:
        return "☕"
    if ext in FILE_ICON_MD:
        return "[M↓]"
    if ext in FILE_ICON_DLL:
        return "🔗"
    if ext in FILE_ICON_CODE:
        return "</>"
    if ext == ".xls" or ext in FILE_ICON_SHEET:
        return "≡"
    if ext in FILE_ICON_VIDEO:
        return "▶"
    if ext in FILE_ICON_IMAGE:
        return "🏔"
    if ext in FILE_ICON_AUDIO:
        return "♪"
    if ext in FILE_ICON_ARCH:
        return "📦"
    return FILE_ICON_ELSE


def icon_cell(icon):
    """把图标补齐到固定显示宽度，保证后面的文件名竖着对齐"""
    pad = ICON_W - text_width(icon)
    return icon + " " * max(0, pad)


FILE_TYPE_DESC = {
    ".sesx": "Adobe Audition 会话",
    ".prproj": "Adobe Premiere 工程",
    ".psd": "Adobe Photoshop 文档", ".psb": "Adobe Photoshop 大文档",
    ".indd": "Adobe InDesign 文档", ".indb": "Adobe InDesign 书籍",
    ".ai": "Illustrator 绘图",
    ".fla": "Adobe Flash 源文件",
    ".docx": "Word 文档", ".doc": "Word 97-2003 文档",
    ".pptx": "PowerPoint 演示文稿", ".ppt": "PowerPoint 97-2003 演示",
    ".pdf": "PDF 文档",
    ".csv": "CSV 表格", ".tsv": "TSV 表格",
    ".txt": "文本文档", ".md": "Markdown 文档", ".rtf": "RTF 文档",
    ".vcf": "vCard 联系人名片",
    ".vmdk": "VMware Virtual Disk File",
    ".vhd": "Virtual Hard Disk File",
    ".vdi": "VirtualBox Disk Image",
    ".json": "JSON 数据", ".xml": "XML 数据", ".yaml": "YAML 配置",
    ".yml": "YAML 配置", ".toml": "TOML 配置", ".ini": "INI 配置",
    ".sh": "Shell 脚本", ".bash": "Shell 脚本", ".zsh": "Zsh 脚本",
    ".py": "Python 源码", ".c": "C 源码", ".h": "C 头文件",
    ".cpp": "C++ 源码", ".js": "JavaScript", ".ts": "TypeScript",
    ".rs": "Rust 源码", ".go": "Go 源码", ".java": "Java 源码",
    ".apk": "Android 安装包", ".deb": "Debian 包",
    ".exe": "Windows 应用程序", ".dll": "Windows 可执行扩展插件",
    ".ocx": "Windows ActiveX 控件", ".sys": "Windows 系统驱动",
    ".msi": "Windows 安装包", ".bat": "Windows 批处理",
    ".log": "日志文件", ".db": "数据库文件", ".sqlite": "SQLite 数据库",
    ".jar": "Java Package", ".war": "Java Web 包", ".ear": "Java 企业包",
}


def file_type_desc(name, is_dir=False, is_parent=False, is_exec=False):
    """给「类型」列用的人话描述；目录/父链接单独处理"""
    if is_parent:
        return ""
    if is_dir:
        return "文件夹"
    low = name.lower()
    ext = os.path.splitext(low)[1]
    if ext in FILE_TYPE_DESC:
        return FILE_TYPE_DESC[ext]
    if ext in FILE_ICON_CODE:
        return f"{ext[1:].upper()} 源码"
    if ext in FILE_ICON_HTML:
        return "HTML 网页"
    if ext in FILE_ICON_SHEET:
        return "Excel 工作簿"
    if ext in FILE_ICON_VIDEO:
        return f"{ext[1:].upper()} 视频"
    if ext in FILE_ICON_IMAGE:
        return f"{ext[1:].upper()} 图片"
    if ext in FILE_ICON_AUDIO:
        return f"{ext[1:].upper()} 音频"
    if ext in FILE_ICON_ARCH:
        return "压缩包"
    if is_exec:
        return "可执行程序"
    if ext:
        return f"{ext[1:].upper()} 文件"
    return "文件"


PROP_FIELDS = [
    ("name",  "名称"),
    ("perm",  "权限(八进制)"),
    ("mtime", "修改时间"),
]


def parse_time_input(raw, cur_ts):
    """把输入解析成时间戳：now / +3（天） / 2026-11-27 / 2026-11-27 15:30:00"""
    s = (raw or "").strip()
    low = s.lower()
    if low in ("now", "今天", "现在"):
        return time.time()
    m = re.fullmatch(r"[+-]\d+", s)
    if m:
        return cur_ts + int(s) * 86400
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(s, fmt).timestamp()
        except ValueError:
            continue
    return None


FOLDOPTS = [
    ("show_hidden", "显示隐藏的文件、文件夹或驱动器", "bool"),
    ("hide_ext", "隐藏已知文件类型的扩展名", "bool"),
    ("dirs_first", "文件夹排在文件前面", "bool"),
    ("sort_key", "排序方式（名称/大小/修改日期/类型）", "cycle"),
    ("sort_reverse", "反向排序（大→小 / 新→旧）", "bool"),
    ("show_size", "列表显示大小列", "bool"),
    ("show_mtime", "列表显示修改日期列", "bool"),
    ("show_perm", "列表显示权限列", "bool"),
    ("show_type", "列表显示类型描述列（Excel 工作簿 / PNG 图片 …）", "bool"),
]


def perm_short(mode, is_dir):
    if not mode:
        return "----"
    return ("d" if is_dir else "-") + f"{mode & 0o777:03o}"


def sort_entries(entries, parent_entry=None):
    """按 文件夹显示选项 过滤隐藏文件并排序；parent_entry 永远置顶"""
    show_hidden = bool(PREFS.get("show_hidden", False))
    dirs_first = bool(PREFS.get("dirs_first", True))
    key = PREFS.get("sort_key", "name")
    if key not in SORT_KEYS:
        key = "name"
    rev = bool(PREFS.get("sort_reverse", False))

    head = [parent_entry] if parent_entry else []
    tail = [e for e in entries if not e.get("is_parent_link")]
    if not show_hidden:
        tail = [e for e in tail if not str(e.get("name", "")).startswith(".")]

    if key == "size":
        kf = lambda e: (e.get("size") or 0)
    elif key == "mtime":
        kf = lambda e: (e.get("mtime") or 0.0)
    elif key == "type":
        kf = lambda e: (os.path.splitext(str(e.get("name", "")))[1].lower(),
                        str(e.get("name", "")).lower())
    else:
        kf = lambda e: str(e.get("name", "")).lower()
    tail.sort(key=kf, reverse=rev)
    if dirs_first:
        tail = ([e for e in tail if e.get("is_dir")]
                + [e for e in tail if not e.get("is_dir")])
    return head + tail


def menu_hit_boxes():
    """菜单栏文案的横向区间：[(x1, x2, 标题)]，供鼠标点选用"""
    boxes = []
    x = 0
    for title, _items in MENUS:
        boxes.append((x, x + len(title) + 1, title))
        x += len(title) + 2
    return boxes


def folder_stats(path):
    """文件夹直下一层的统计：文件数/目录数/总条目 + 所在分区剩余空间"""
    files = dirs = 0
    try:
        with os.scandir(path) as it:
            for _e in it:
                if _e.is_dir(follow_symlinks=False):
                    dirs += 1
                else:
                    files += 1
    except OSError:
        pass
    free = total = None
    try:
        st = os.statvfs(path)
        free = st.f_bavail * st.f_frsize
        total = st.f_blocks * st.f_frsize
    except OSError:
        pass
    return files, dirs, free, total


def props_lines(paths):
    """为选中项生成属性面板文本行"""
    lines = []
    head_count = len(paths)
    if head_count > 1:
        total = items = 0
        for p in paths:
            try:
                if os.path.isdir(p) and not os.path.islink(p):
                    b, n = dir_usage(p)
                    total += b
                    items += n
                else:
                    total += os.lstat(p).st_size
                    items += 1
            except OSError:
                pass
        lines.append(f"Selection     : {head_count} item(s)")
        lines.append(f"Total size    : {human_size(total)}  ({total} bytes)")
        lines.append(f"Items inside  : {items}")
        lines.append("")
    for p in paths[:12]:
        name = os.path.basename(p.rstrip("/")) or p
        lines.append(f"── {name}")
        try:
            lst = os.lstat(p)
        except OSError as e:
            lines.append(f"   status      : 无法读取（{getattr(e, 'strerror', None) or e}）")
            continue
        is_link = os.path.islink(p)
        is_dir = os.path.isdir(p) and not is_link
        kind = "目录" if is_dir else ("符号链接" if is_link else "文件")
        lines.append(f"   type        : {kind}")
        lines.append(f"   path        : {p}")
        if is_link:
            try:
                lines.append(f"   link to     : {os.readlink(p)}")
            except OSError:
                pass
        if is_dir:
            b, n = dir_usage(p)
            lines.append(f"   size        : {human_size(b)}  ({b} bytes, {n} items)")
            files, dirs, free, total = folder_stats(p)
            lines.append(f"   contents    : {files} 文件 / {dirs} 目录")
            if free is not None:
                lines.append(f"   disk free   : {human_size(free)} / {human_size(total)}"
                             f"  ({100.0 * free / total:.0f}% 可用)")
        else:
            lines.append(f"   size        : {human_size(lst.st_size)}  ({lst.st_size} bytes)")
        lines.append(f"   permission  : {perm_text(lst)}")
        lines.append(f"   owner/group : {lst.st_uid} / {lst.st_gid}")
        lines.append(f"   modified    : {fmt_time(lst.st_mtime)}")
        lines.append(f"   accessed    : {fmt_time(lst.st_atime)}")
        lines.append(f"   inode/links : {lst.st_ino} / {lst.st_nlink}")
        parent = os.path.dirname(p.rstrip("/")) or "/"
        try:
            lines.append(f"   parent dir  : {parent} (writable={os.access(parent, os.W_OK)})")
        except OSError:
            pass
        lines.append("")
    if head_count > 12:
        lines.append(f"… 其余 {head_count - 12} 项略")
    return lines


def pick_start_dir(start_mode, argv_dir):
    """按策略挑选启动目录 -> (目录, 来源说明)

    default=默认路径 / argv=命令行指定 / cwd=当前目录 / last=上次运行目录
    显式命令行路径永远优先（此时来源记为命令行参数）。
    """
    if argv_dir:
        return argv_dir, "命令行参数"
    if start_mode not in START_MODES:
        start_mode = "default"
    if start_mode == "cwd":
        return os.getcwd(), "当前目录"
    if start_mode == "last":
        last = PREFS.get("last_dir")
        if last:
            return last, "上次运行目录"
        return PREFS.get("default_dir"), "上次运行目录(未记录→默认路径)"
    if start_mode == "argv":
        return PREFS.get("default_dir"), "默认路径(本次未给命令行参数)"
    return PREFS.get("default_dir"), "默认路径"


def resolve_start_path(raw):
    """解析命令行路径 -> (目录, 预选文件或None, 提示信息)

    规则：
      · 目录 → 直接从该目录启动
      · 文件 → 进入它所在目录，并预勾选这个文件
      · 不存在 → 逐级向上回退到最近存在的父目录，返回提示，绝不抛异常
    """
    raw = (raw or "").strip()
    if not raw:
        return None, None, ""
    p = os.path.abspath(os.path.expanduser(raw))
    if os.path.isfile(p):
        return (os.path.dirname(p) or "/"), p, ""
    if os.path.isdir(p):
        return p, None, ""
    miss = p
    guard = 0
    while not os.path.isdir(p) and guard < 256:
        parent = os.path.dirname(p.rstrip("/")) or "/"
        if parent == p:
            break
        p = parent
        guard += 1
    if os.path.isdir(p):
        return p, None, f"启动路径不存在: {miss} → 已改用 {p}"
    return None, None, f"启动路径不存在: {miss}"


# ============ RAW stdin reader: UTF-8 chars + ANSI keys + mouse reports ============
class RawKeyReader:
    def __init__(self):
        self.buf = b""
        self.fd = sys.stdin.fileno()

    def available(self):
        return bool(select.select([self.fd], [], [], 0.01)[0])

    def read_one(self):
        while self.available():
            c = os.read(self.fd, 1)
            if not c:
                return None
            self.buf += c

        if not self.buf:
            return None

        # ESC 单独按下 vs ESC 引导的 Alt 组合：留 20ms 看看后面还有没有字节
        if self.buf == b"\x1b":
            if select.select([self.fd], [], [], 0.02)[0]:
                try:
                    more = os.read(self.fd, 32)
                except OSError:
                    more = b""
                if more:
                    self.buf += more

        b0 = self.buf[0]

        # --- Alt + Backspace / Enter（Termux 发 ESC 前缀）---
        if self.buf.startswith(b"\x1b\x7f") or self.buf.startswith(b"\x1b\x08"):
            self.buf = self.buf[2:]
            return "ALT_BS"
        if self.buf.startswith(b"\x1b\r") or self.buf.startswith(b"\x1b\n"):
            self.buf = self.buf[2:]
            return "ALT_ENTER"

        # --- F1-F4：ESC O P/Q/R/S ---
        if self.buf.startswith(b"\x1bO") and len(self.buf) >= 3:
            fn = {b"P": "F1", b"Q": "F2", b"R": "F3", b"S": "F4"}.get(self.buf[2:3])
            if fn:
                self.buf = self.buf[3:]
                return fn

        # --- Alt + 字母（Termux 发 ESC 前缀）：ESC + 可打印字符 → ALT_X ---
        if self.buf.startswith(b"\x1b") and len(self.buf) > 1:
            nxt = self.buf[1:2]
            if 32 <= nxt[0] < 127 and nxt != b"[":
                self.buf = self.buf[2:]
                return "ALT_" + chr(nxt[0]).upper()

        # --- Mouse report: ESC [ < button ; x ; y M/m  (1006 mode) ---
        double_esc = self.buf.startswith(b"\x1b\x1b")

        if self.buf.startswith(b"\x1b\x1b"):
            self.buf = self.buf[1:]   # 只留一个引导 ESC，继续按 CSI 解析

        if self.buf.startswith(b"\x1b[<"):
            endM = self.buf.find(b"M")
            endm = self.buf.find(b"m")
            cands = [x for x in (endM, endm) if x != -1]
            if not cands:
                return None
            end = min(cands)
            body = self.buf[3:end]
            pressed = (self.buf[end:end + 1] == b"M")
            self.buf = self.buf[end + 1:]
            try:
                parts = body.split(b";")
                btn, x, y = int(parts[0]), int(parts[1]), int(parts[2])
                return ("MOUSE", btn, x, y, pressed)
            except Exception:
                return None

        # --- CSI（可能带参数）：ESC[1;3D / ESC[5~ 等 ---
        if self.buf.startswith(b"\x1b["):
            i = 2
            while i < len(self.buf) and not (0x40 <= self.buf[i] <= 0x7e):
                i += 1
            if i >= len(self.buf):
                return None          # 序列还没收完
            seq = self.buf[:i + 1]
            self.buf = self.buf[i + 1:]
            final = chr(seq[-1])
            params = seq[2:-1].decode("ascii", "ignore")
            mod = 1
            if ";" in params:
                parts_mod = params.split(";")
                try:
                    mod = int(parts_mod[1] or 1)
                except ValueError:
                    mod = 1
            arrow = {"A": "UP", "B": "DOWN", "C": "RIGHT", "D": "LEFT"}.get(final)
            if arrow:
                # 修饰符 3/4/5/6/7/8 = Alt/Alt+Shift/Ctrl/Ctrl+Shift/Ctrl+Alt/...
                return ("ALT_" + arrow) if (mod >= 3 or double_esc) else arrow
            if final == "u":          # kitty / CSI-u: ESC[13;5u = Ctrl+Enter
                pp = params.split(";")
                if len(pp) == 2 and pp[0] in ("13", "10"):
                    try:
                        mm = int(pp[1])
                    except ValueError:
                        mm = 1
                    if mm == 5:
                        return "CTRL_ENTER"
                    if mm == 3:
                        return "ALT_ENTER"
                    if mm == 1:
                        return "ENTER"
            if final == "H":
                return ("ALT_HOME" if (mod >= 3 or double_esc) else "HOME")
            if final == "F":
                return ("ALT_END" if (mod >= 3 or double_esc) else "END")
            pnum = params.rstrip("~")
            if final == "~":
                base, _, mstr = pnum.partition(";")     # ESC[3;2~ = Shift+Delete
                try:
                    m = int(mstr) if mstr else 1
                except ValueError:
                    m = 1
                special = {"1": "HOME", "2": "INS", "3": "DELETE",
                           "4": "END", "5": "PGUP", "6": "PGDN",
                           "7": "HOME", "8": "END", "13": "ENTER",
                           "11": "F1", "12": "F2", "13": "F3", "14": "F4",
                           "15": "F5", "17": "F6", "18": "F7", "19": "F8",
                           "20": "F9", "21": "F10", "23": "F11",
                           "24": "F12"}.get(base)
                if special:
                    if m == 2:                 # Shift
                        return "SHIFT_" + special
                    if m == 5:                 # Ctrl
                        return "CTRL_" + special
                    return special
            return "ESC"

        if b0 == 27:
            self.buf = self.buf[1:]
            return "ESC"
        if b0 in (13, 10):
            self.buf = self.buf[1:]
            return "ENTER"
        if b0 in (8, 127):
            self.buf = self.buf[1:]
            return "BACKSPACE"

        if (b0 & 0x80) == 0:
            ch = self.buf[:1].decode("ascii")
            self.buf = self.buf[1:]
            return ch

        try:
            s = self.buf.decode("utf-8")
            ch = s[0]
            self.buf = self.buf[len(ch.encode("utf-8")):]
            return ch
        except UnicodeDecodeError:
            return None


# ================= 虚拟硬盘（不挂载）· 用户态分区表 + 文件系统驱动 =================
VD_SECTOR = 512
VD_EOC12 = 0xFF8
VD_EOC16 = 0xFFF8
VD_EOC32 = 0x0FFFFFF8


class VDError(Exception):
    """虚拟硬盘 / 文件系统层错误（一句话直接给用户看）"""


def _vd_u16(b, o):
    return struct.unpack_from("<H", b, o)[0]


def _vd_u32(b, o):
    return struct.unpack_from("<I", b, o)[0]


def _vd_u64(b, o):
    return struct.unpack_from("<Q", b, o)[0]


class VDImage:
    """把 RAW / VMDK(flat,sparse) / VHD(固定) 抽象成「按 512 扇区读写」的块设备"""

    def __init__(self, path):
        self.path = os.path.abspath(path)
        self.kind = ""
        self.desc = ""
        self.writable = True
        self.sectors = 0
        self._fh = None
        self._data_off = 0
        self._flat = ""
        self._grain = 128
        self._num_gte = 512
        self._gd_off = 0
        self._grain_cache = {}
        self._gt_cache = {}
        self._last_grain = None
        self._last_data = b""
        self._open()

    # ---------- 打开 / 识别 ----------
    def _open(self):
        try:
            size = os.path.getsize(self.path)
        except OSError as e:
            raise VDError(f"打不开镜像：{e}")
        with open(self.path, "rb") as f:
            head = f.read(1024)
            f.seek(max(0, size - 1024))
            tail = f.read(1024)
        if head[:4] == b"KDMV":
            self._open_vmdk_sparse(head)
            return
        if head[:4] == b"QFI\xfb":
            raise VDError("qcow2 暂不支持：qemu-img convert -O raw in.qcow2 out.img")
        if head[64:68] == b"\x7f\x10\xda\xbe":
            raise VDError("VDI 暂不支持：VBoxManage clonemedium disk a.vdi a.img --format RAW")
        if tail[-512:-504] == b"conectix" or head[:8] == b"conectix":
            self._open_vhd(head, tail)
            return
        if size < 400000 and b"createType" in head and b"RW" in head:
            if self._open_vmdk_desc(head, size):
                return
        self._open_raw(size)

    def _open_raw(self, size):
        self.kind = "raw"
        self.desc = "RAW / IMG"
        self.sectors = size // VD_SECTOR
        self._fh = open(self.path, "r+b", buffering=0)
        self.writable = True

    def _open_vmdk_desc(self, head, size):
        try:
            text = head.decode("utf-8", "replace")
        except Exception:
            return False
        base = os.path.dirname(self.path)
        for ln in text.splitlines():
            m = re.match(r'\s*RW\s+(\d+)\s+(FLAT|SPARSE|ZERO)\s+"?([^"]+)"?', ln)
            if not m:
                continue
            if m.group(2) != "FLAT":
                raise VDError("描述符指向了 SPARSE 扩展：先用 vmware-vdiskmanager / qemu-img 合并成 flat")
            flat = os.path.join(base, m.group(3))
            if not os.path.exists(flat):
                raise VDError(f"描述符里的数据文件不存在：{m.group(3)}")
            self._flat = flat
            self._fh = open(flat, "r+b", buffering=0)
            self._data_off = 0
            self.sectors = int(m.group(1))
            self.kind = "vmdk-flat"
            self.desc = f"VMDK flat（{os.path.basename(flat)}）"
            self.writable = True
            return True
        return False

    def _open_vmdk_sparse(self, head):
        cap = _vd_u64(head, 12)
        grain = _vd_u64(head, 20) or 128
        num_gte = _vd_u32(head, 44) or 512
        gd_off = _vd_u64(head, 56)
        if not cap or gd_off <= 0:
            raise VDError("VMDK 稀疏头损坏（capacity / gdOffset 读到 0）")
        self.kind = "vmdk-sparse"
        self.desc = "VMDK 稀疏（monolithicSparse）"
        self.sectors = cap
        self._grain = grain
        self._num_gte = num_gte
        self._gd_off = gd_off
        self._fh = open(self.path, "r+b", buffering=0)
        self.writable = True

    def _open_vhd(self, head, tail):
        foot = tail[-512:]
        if foot[:8] != b"conectix":
            raise VDError("VHD 尾部没有 conectix 标记，文件可能被截断")
        dtype = struct.unpack_from(">I", foot, 60)[0]
        cur = struct.unpack_from(">Q", foot, 48)[0]
        if dtype != 2:
            raise VDError("只支持固定大小 VHD（dynamic / differencing 先转换）")
        self.kind = "vhd-fixed"
        self.desc = "VHD 固定大小"
        self.sectors = cur // VD_SECTOR
        self._fh = open(self.path, "r+b", buffering=0)
        self.writable = True
        try:
            # 固定 VHD：数据区从 0 开始，512 字节尾在最后
            if os.path.getsize(self.path) < cur + 512:
                raise VDError("VHD 数据区长度不够（可能被截断）")
        except OSError as e:
            raise VDError(f"读 VHD 失败：{e}")

    # ---------- 稀疏映射 ----------
    def _gd_entry(self, gid):
        if gid in self._gt_cache:
            return self._gt_cache[gid]
        self._fh.seek(self._gd_off * VD_SECTOR + gid * 4)
        raw = self._fh.read(4)
        val = _vd_u32(raw, 0) if len(raw) == 4 else 0
        self._gt_cache[gid] = val
        return val

    def _gt_entry(self, gid, idx):
        gt = self._gd_entry(gid)
        if not gt:
            return 0
        self._fh.seek(gt * VD_SECTOR + idx * 4)
        raw = self._fh.read(4)
        return _vd_u32(raw, 0) if len(raw) == 4 else 0

    def _sparse_grain(self, lba):
        goff = self._gt_entry_by_lba(lba)
        if not goff or goff == 1:
            return b"\x00" * VD_SECTOR
        self._fh.seek(goff * VD_SECTOR + (lba % self._grain) * VD_SECTOR)
        raw = self._fh.read(VD_SECTOR)
        return raw if len(raw) == VD_SECTOR else b"\x00" * VD_SECTOR

    def _gt_entry_by_lba(self, lba):
        gid = lba // self._grain
        gt_n = gid // self._num_gte          # 第几个 GT（对应 GD 的第几项）
        idx = gid % self._num_gte            # GT 里的第几项
        gt = self._gd_entry(gt_n)
        if not gt:
            return 0
        self._fh.seek(gt * VD_SECTOR + idx * 4)
        raw = self._fh.read(4)
        return _vd_u32(raw, 0) if len(raw) == 4 else 0

    def _sparse_alloc_grain(self, lba):
        gid = lba // self._grain
        gt_n = gid // self._num_gte
        idx = gid % self._num_gte
        gt = self._gd_entry(gt_n)
        if not gt:
            self._fh.seek(0, 2)
            end = (self._fh.tell() + VD_SECTOR - 1) // VD_SECTOR
            gt = end
            self._fh.seek(gt * VD_SECTOR)
            self._fh.write(b"\x00" * (self._num_gte * 4))
            self._fh.seek(self._gd_off * VD_SECTOR + gt_n * 4)
            self._fh.write(struct.pack("<I", gt))
            self._gt_cache[gt_n] = gt
        self._fh.seek(gt * VD_SECTOR + idx * 4)
        raw = self._fh.read(4)
        cur = _vd_u32(raw, 0) if len(raw) == 4 else 0
        if cur and cur != 1:
            return cur
        self._fh.seek(0, 2)
        end = (self._fh.tell() + VD_SECTOR - 1) // VD_SECTOR
        self._fh.seek(end * VD_SECTOR)
        self._fh.write(b"\x00" * (self._grain * VD_SECTOR))
        self._fh.seek(gt * VD_SECTOR + idx * 4)
        self._fh.write(struct.pack("<I", end))
        return end

    # ---------- 读写 ----------
    def read(self, lba, count=1):
        if count <= 0 or lba < 0:
            return b""
        if self.sectors and lba >= self.sectors:
            return b""
        if self.sectors and lba + count > self.sectors:
            count = self.sectors - lba
        if self.kind in ("raw", "vmdk-flat", "vhd-fixed"):
            self._fh.seek(self._data_off + lba * VD_SECTOR)
            data = self._fh.read(count * VD_SECTOR)
            if len(data) < count * VD_SECTOR:
                data += b"\x00" * (count * VD_SECTOR - len(data))
            return data
        out = bytearray()
        for i in range(count):
            out += self._sparse_grain(lba + i)
        return bytes(out)

    def write(self, lba, data):
        if not self.writable:
            raise VDError("这个镜像是只读的")
        if len(data) % VD_SECTOR:
            data += b"\x00" * (VD_SECTOR - len(data) % VD_SECTOR)
        n = len(data) // VD_SECTOR
        if self.sectors and lba + n > self.sectors:
            raise VDError("写入超出镜像容量")
        if self.kind in ("raw", "vmdk-flat", "vhd-fixed"):
            self._fh.seek(self._data_off + lba * VD_SECTOR)
            self._fh.write(data)
            return
        for i in range(n):
            off = self._sparse_alloc_grain(lba + i)
            self._fh.seek(off * VD_SECTOR +
                          ((lba + i) % self._grain) * VD_SECTOR)
            self._fh.write(data[i * VD_SECTOR:(i + 1) * VD_SECTOR])

    def read_bytes(self, off, n):
        if n <= 0:
            return b""
        first = off // VD_SECTOR
        last = (off + n - 1) // VD_SECTOR
        data = self.read(first, last - first + 1)
        s = off - first * VD_SECTOR
        return data[s:s + n]

    def write_bytes(self, off, data):
        if not data:
            return
        first = off // VD_SECTOR
        pad0 = off - first * VD_SECTOR
        need = pad0 + len(data)
        cnt = (need + VD_SECTOR - 1) // VD_SECTOR
        old = self.read(first, cnt)
        buf = bytearray(old)
        buf[pad0:pad0 + len(data)] = data
        self.write(first, bytes(buf))

    def flush(self):
        try:
            self._fh.flush()
        except OSError:
            pass

    def close(self):
        if self._fh:
            try:
                self._fh.flush()
            except OSError:
                pass
            try:
                self._fh.close()
            except OSError:
                pass
            self._fh = None


VD_MBR_TYPES = {
    0x01: "FAT12", 0x04: "FAT16 <32M", 0x06: "FAT16", 0x0B: "FAT32",
    0x0C: "FAT32 LBA", 0x07: "NTFS/exFAT", 0x0E: "FAT16 LBA", 0x82: "Linux swap",
    0x83: "Linux", 0x85: "Linux 扩展", 0x8E: "Linux LVM", 0xA5: "FreeBSD",
    0xAF: "HFS+", 0xEE: "GPT 保护", 0xEF: "EFI", 0x05: "扩展", 0x0F: "扩展 LBA",
}

GPT_TYPES = {
    "EBD0A0A2-B9E5-4433-87C0-68B6B72699C7": "GPT 基本数据",
    "C12A7328-F81F-11D2-BA4B-00A0C93EC93B": "EFI 系统分区",
    "21686148-6449-6E6F-744E-656564454649": "BIOS 引导分区",
    "E3C9E316-0B5C-4DB8-817D-F92DF00215AE": "微软保留(MSR)",
    "0FC63DAF-8483-4772-8E79-3D69D8477DE4": "Linux 数据分区",
}


def vd_read_partitions(img):
    """解析分区表：返回 (label, [分区字典])；没有分区表就当成「整盘一个分区」"""
    parts = []
    note = ""
    try:
        head = img.read(0, 1)
    except Exception as e:
        raise VDError(f"读扇区 0 失败：{e}")
    label = "none"
    if len(head) == VD_SECTOR and head[510:512] == b"\x55\xaa":
        is_gpt = any(head[446 + i * 16 + 4] == 0xEE for i in range(4))
        if is_gpt:
            label = "gpt"
            hdr = img.read(1, 1)
            if hdr[:8] != b"EFI PART":
                raise VDError("有保护性 MBR，但 LBA1 不是 GPT 头")
            ent_lba = _vd_u64(hdr, 72)
            num = _vd_u32(hdr, 80)
            esz = _vd_u32(hdr, 84) or 128
            if num > 256:
                num = 256
            for i in range(num):
                e = img.read_bytes(ent_lba * VD_SECTOR + i * esz, esz)
                if len(e) < 56 or e[0:16] == b"\x00" * 16:
                    continue
                lba0 = _vd_u64(e, 32)
                lba1 = _vd_u64(e, 40)
                if not lba1 or lba1 < lba0:
                    continue
                tg = e[0:16].hex().upper()
                tg = (tg[0:8] + "-" + tg[8:12] + "-" + tg[12:16] + "-"
                      + tg[16:20] + "-" + tg[20:32])
                nm = ""
                try:
                    nm = e[56:128].decode("utf-16-le", "ignore").split("\x00")[0]
                except Exception:
                    nm = ""
                parts.append({"num": i + 1, "lba0": lba0, "lba1": lba1,
                              "type": GPT_TYPES.get(tg, tg[:12] + "…"),
                              "name": nm})
        else:
            label = "msdos"
            nlog = 5
            for i in range(4):
                e = head[446 + i * 16:446 + (i + 1) * 16]
                typ = e[4]
                lba0 = _vd_u32(e, 8)
                cnt = _vd_u32(e, 12)
                if typ == 0 or cnt == 0:
                    continue
                if typ in (0x05, 0x0F, 0x85):
                    ext = lba0
                    guard = 0
                    while ext and guard < 64:
                        ebr = img.read(ext, 1)
                        if len(ebr) < VD_SECTOR or ebr[510:512] != b"\x55\xaa":
                            break
                        e1 = ebr[446:462]
                        t1 = e1[4]
                        s1 = _vd_u32(e1, 8)
                        c1 = _vd_u32(e1, 12)
                        if t1 and c1:
                            parts.append({"num": nlog, "lba0": ext + s1,
                                          "lba1": ext + s1 + c1 - 1,
                                          "type": VD_MBR_TYPES.get(t1, f"0x{t1:02X}"),
                                          "name": ""})
                            nlog += 1
                        e2 = ebr[462:478]
                        if e2[4] in (0x05, 0x0F, 0x85):
                            ext = ext + _vd_u32(e2, 8)
                        else:
                            ext = 0
                        guard += 1
                    continue
                parts.append({"num": i + 1, "lba0": lba0, "lba1": lba0 + cnt - 1,
                              "type": VD_MBR_TYPES.get(typ, f"0x{typ:02X}"),
                              "name": ""})
            if not parts:
                note = "MBR 在，但四个分区项都是空的"
    else:
        note = "没有 MBR 签名"

    if not parts:
        # 超级软盘 / 整盘一个文件系统（小 VHD、单分区镜像常见）
        fs = vd_probe_fs(img, 0)
        if fs:
            parts.append({"num": 1, "lba0": 0,
                          "lba1": max(0, img.sectors - 1),
                          "type": "无分区表（整盘）", "name": ""})
            label = "none"
        else:
            raise VDError("既没有分区表，扇区 0 也不是文件系统" + (f"（{note}）" if note else ""))
    return label, parts


def vd_probe_fs(img, lba0, lba1=None):
    """在分区首扇区探测文件系统类型"""
    try:
        b = img.read(lba0, 1)
    except Exception:
        return None
    if len(b) < VD_SECTOR:
        return None
    if b[0] in (0xEB, 0xE9) and b[11:13] and b[13] and \
            (b[54:57] == b"FAT" or b[82:87] == b"FAT32"):
        tag = "FAT32" if b[82:87] == b"FAT32" else "FAT"
        return {"kind": "fat", "tag": tag}
    if b[3:11] == b"NTFS    ":
        return {"kind": "ntfs", "tag": "NTFS"}
    if b[3:11] == b"EXFAT   ":
        return {"kind": "exfat", "tag": "exFAT"}
    sb = img.read_bytes(lba0 * VD_SECTOR + 1024, 1024)
    if len(sb) >= 0x3A and _vd_u16(sb, 56) == 0xEF53:
        return {"kind": "ext", "tag": "ext2/3/4"}
    iso = img.read_bytes(lba0 * VD_SECTOR + 0x8001, 5)
    if iso == b"CD001":
        return {"kind": "iso", "tag": "ISO9660"}
    return None


def vd_open_fs(img, lba0, lba1=None):
    """按探测结果打开文件系统驱动；不认识的类型直接报错"""
    info = vd_probe_fs(img, lba0, lba1)
    if not info:
        raise VDError("这个分区里没认出文件系统（不是 FAT/NTFS/exFAT/ext/ISO9660）")
    kind = info["kind"]
    if kind == "fat":
        return FatFS(img, lba0, lba1)
    if kind == "ext":
        return ExtFS(img, lba0, lba1)
    if kind == "ntfs":
        return NTFSFS(img, lba0, lba1)
    if kind == "exfat":
        return ExFatFS(img, lba0, lba1)
    if kind == "iso":
        return IsoFS(img, lba0, lba1)
    raise VDError(f"未知文件系统：{kind}")


def fs_edit_only_text(fs):
    try:
        t = (fs.statfs() or {}).get("type") or "这个分区"
    except Exception:
        t = "这个分区"
    return f"{t} 首版只支持覆盖已有文件内容；新建/删除/改名要动位图和目录 B 树，暂不支持"


def fs_ro_text(fs, act="改"):
    """只读文件系统的统一中文提示（按真实类型说话，不笼统说 ext/NTFS）"""
    try:
        t = (fs.statfs() or {}).get("type") or "这个分区"
    except Exception:
        t = "这个分区"
    if t.startswith("ext"):
        t = "ext2/3/4"
    return f"{t} 是只读模式：能浏览、能看内容、能导出，不能{act}"


VD_SECTOR = 512



FT_EPOCH = 116444736000000000  # 1601->1970 in 100ns

def ft2ts(v):
    if not v: return 0
    return int(v/10_000_000 - FT_EPOCH//10_000_000)

class NTFSFS:
    can_create=True
    attr_writable=False
    def __init__(self, img, lba0, lba1=None):
        self.img=img; self.lba0=lba0; self.base=lba0*VD_SECTOR
        self.writable=True
        b=bytes(img.read_bytes(self.base,512))
        if len(b)<512 or b[3:11]!=b"NTFS    ":
            raise VDError("不是 NTFS 引导扇区")
        self.bps=_vd_u16(b,0x0B) or 512
        self.spc=b[0x0D] or 1
        self.cluster_bytes=self.bps*self.spc
        if self.bps not in (512,1024,2048,4096) or self.cluster_bytes>65536:
            raise VDError(f"NTFS 参数异常：bps={self.bps} spc={self.spc}")
        self.total_sectors=_vd_u64(b,0x28)
        self.mft_lcn=_vd_u64(b,0x30)
        self.mirr_lcn=_vd_u64(b,0x38)
        # 0xF6 这类是 2 的补码形式：256-0xF6=10 → 1024 字节（XP 默认就是 1024）
        self.rec_size=(1<<(256-b[0x40])) if b[0x40]>=0x80 else (b[0x40]*self.cluster_bytes)
        if self.rec_size<512 or self.rec_size>65536:
            raise VDError(f"NTFS 记录大小异常：{self.rec_size}")
        self.ib_size=(1<<(256-b[0x44])) if b[0x44]>=0x80 else (b[0x44]*self.cluster_bytes)
        if self.ib_size<512 or self.ib_size>65536:
            self.ib_size=self.cluster_bytes
        self.serial=_vd_u64(b,0x48)
        self._rec_cache={}
        self._dir_cache={}
        self._free_cache=None
        self._label_cache=None
        self.mft_attr={"runs":[(0,128,self.mft_lcn)],"real":128*self.cluster_bytes}
        rec0=self._read_record(0)
        a=self._attr(rec0,0x80)
        if not a or a["res"]:
            raise VDError("$MFT 没有数据流，读不了")
        self.mft_attr=a
        self.mft_runs=a["runs"]
        self._rec_cache={}
        self._dir_cache={}

    # ---------- 底层 ----------
    def _cluster_off(self,c):
        return c*self.cluster_bytes

    def _decode_runs(self, raw, start_vcn=0):
        runs=[]; vcn=start_vcn; pos=0; lcn=0
        while pos < len(raw):
            h=raw[pos]; pos+=1
            if h==0: break
            ln=h&0x0F; lo=(h>>4)&0x0F
            if ln==0 or pos+ln+lo>len(raw): break
            n=int.from_bytes(raw[pos:pos+ln],"little"); pos+=ln
            if lo:
                d=int.from_bytes(raw[pos:pos+lo],"little",signed=True); pos+=lo
                lcn+=d
                runs.append((vcn, vcn+n, lcn))
            else:
                runs.append((vcn, vcn+n, None))
                lcn=0
            vcn+=n
        return runs

    def _read_stream(self, attr, offset, length):
        """按 VCN 映射读非驻留流；稀疏段补 0"""
        runs=attr["runs"]; out=bytearray(); end=offset+length
        cur=offset
        for vs,ve,lcn in runs:
            rs=vs*self.cluster_bytes; re=ve*self.cluster_bytes
            if re<=cur: continue
            if rs>=end: break
            if rs>cur:
                gap=min(rs,end)-cur
                out+=b"\x00"*gap; cur+=gap
                if cur>=end: break
            take=min(end,re)-cur
            if take<=0: continue
            if lcn is None:
                out+=b"\x00"*take
            else:
                phys=self.base+lcn*self.cluster_bytes+(cur-rs)
                out+=self.img.read_bytes(phys,take)
            cur+=take
            if cur>=end: break
        if len(out)<length:
            out+=b"\x00"*(length-len(out))
        return bytes(out[:length])

    def _fixup(self, raw, magic):
        if raw[:4]!=magic:
            raise VDError(f"记录魔数不对：{raw[:4]!r}（期望 {magic!r}）")
        uo=_vd_u16(raw,4); uc=_vd_u16(raw,6)
        if uc<1 or uo+uc*2>len(raw):
            raise VDError("USA 偏移越界")
        usn=raw[uo:uo+2]
        for i in range(1,uc):
            end=i*512
            if end>len(raw): break
            raw[end-2:end]=raw[uo+2*i:uo+2*i+2]
        return raw

    def _parse_record(self, raw, num):
        raw=bytearray(raw)
        used=_vd_u32(raw,0x18) or len(raw)
        aoff=_vd_u16(raw,0x14)
        attrs=[]
        guard=0
        while aoff+8<=min(used,len(raw)) and guard<200:
            guard+=1
            t=_vd_u32(raw,aoff); n=_vd_u32(raw,aoff+4)
            if t in (0,0xFFFFFFFF) or n<8:
                break
            if aoff+n>len(raw): break
            nr=raw[aoff+8]; nlen=raw[aoff+9]; noff=_vd_u16(raw,aoff+0x0A)
            flags=_vd_u16(raw,aoff+0x0C)
            name=""
            if nlen and aoff+noff+2*nlen<=len(raw):
                name=bytes(raw[aoff+noff:aoff+noff+2*nlen]).decode("utf-16-le","replace")
            if nr==0:
                vlen=_vd_u32(raw,aoff+0x10); voff=_vd_u16(raw,aoff+0x14)
                val=bytes(raw[aoff+voff:aoff+voff+vlen]) if aoff+voff+vlen<=len(raw) else b""
                attrs.append({"type":t,"name":name,"res":True,"val":val,"flags":flags,
                              "off":aoff,"len":n,"voff":voff,"vlen":vlen})
            else:
                start=_vd_u64(raw,aoff+0x10); last=_vd_u64(raw,aoff+0x18)
                roff=_vd_u16(raw,aoff+0x20)
                alloc=_vd_u64(raw,aoff+0x28); real=_vd_u64(raw,aoff+0x30); init=_vd_u64(raw,aoff+0x38)
                runs=self._decode_runs(bytes(raw[aoff+roff:aoff+n]),start)
                attrs.append({"type":t,"name":name,"res":False,"start_vcn":start,
                              "last_vcn":last,"alloc":alloc,"real":real,"init":init,
                              "runs":runs,"flags":flags,"off":aoff,"len":n,"roff":roff})
            aoff+=n
        return {"num":num,"seq":_vd_u16(raw,0x10),"flags":_vd_u16(raw,0x16),
                "dir":bool(_vd_u16(raw,0x16)&2),"attrs":attrs,"used":used}

    def _read_record_raw(self, num):
        off=num*self.rec_size
        raw=bytearray(self._read_stream(self.mft_attr, off, self.rec_size))
        if raw[:4]!=b"FILE":
            raise VDError(f"MFT 记录 {num} 读不到（可能越界/碎片）")
        self._fixup(raw,b"FILE")
        return bytes(raw)

    def _read_record(self, num):
        if num in self._rec_cache: return self._rec_cache[num]
        raw=self._read_record_raw(num)
        rec=self._parse_record(raw,num)
        self._rec_cache[num]=rec
        return rec

    def _attr(self, rec, atype, name=""):
        for a in rec["attrs"]:
            if a["type"]==atype and a["name"]==name:
                return a
        return None

    def _stream_bytes(self, attr, limit=None):
        if attr["res"]:
            v=attr["val"]
            return v[:limit] if limit else v
        real=attr.get("real",0)
        n=min(real,limit) if limit else real
        return self._read_stream(attr,0,n)

    # ---------- 索引 ----------
    def _parse_index_entries(self, buf, hdr_off):
        if hdr_off+0x10>len(buf): return []
        ents_off=_vd_u32(buf,hdr_off); idx_len=_vd_u32(buf,hdr_off+4)
        if ents_off<hdr_off or ents_off>hdr_off+0x1000: return []
        end=hdr_off+idx_len
        if end<=hdr_off or end>len(buf): end=len(buf)
        off=hdr_off+ents_off
        out=[]
        while off+0x10<=end:
            ref=_vd_u64(buf,off)
            ln=_vd_u16(buf,off+8); klen=_vd_u16(buf,off+10); flags=_vd_u16(buf,off+12)
            if ln<0x10 or off+ln>end: break
            key=buf[off+0x10:off+0x10+klen] if klen else b""
            if klen>=0x42 and len(key)>=0x42:
                nl=key[64]; ns=key[65]
                name=bytes(key[66:66+2*nl]).decode("utf-16-le","replace")
                out.append({"ref":ref&0xFFFFFFFFFFFF,"seq":(ref>>48)&0xFFFF,"eoff":off,
                            "parent":_vd_u64(key,0),"name":name,"ns":ns,
                            "flags":_vd_u32(key,56),
                            "mtime":ft2ts(_vd_u64(key,16)),
                            "size":_vd_u64(key,48),
                            "alloc":_vd_u64(key,40)})
            off+=ln
        return out

    def _index_root(self, rec):
        return self._attr(rec,0x90,"$I30") or self._attr(rec,0x90)

    def _index_alloc(self, rec):
        # 目录索引分配流是命名属性 $I30；漏掉名字会导致真实镜像根目录 0 项
        return self._attr(rec,0xA0,"$I30") or self._attr(rec,0xA0)

    def _dir_entries_scan_mft(self, num):
        """索引读不出来时的兜底：直接扫 $MFT 里的 $FILE_NAME，按父目录 ref 过滤"""
        out=[]; seqs={}
        maxrec=min(self.mft_attr.get("real", 0)//self.rec_size, 200000)
        for n in range(maxrec):
            try:
                raw=self._read_record_raw(n)
                rec=self._parse_record(raw,n)
            except Exception:
                continue
            for a in rec["attrs"]:
                if a["type"]!=0x30 or not a["res"] or len(a["val"])<0x42:
                    continue
                key=a["val"]
                if (_vd_u64(key,0)&0xFFFFFFFFFFFF) != num:
                    continue
                nl=key[64]
                name=bytes(key[66:66+2*nl]).decode("utf-16-le","replace")
                if name in (".",".."):
                    continue
                e={"ref":n,"seq":rec.get("seq",0),"eoff":0,
                   "parent":num,"name":name,"ns":key[65],
                   "flags":_vd_u32(key,56),"mtime":ft2ts(_vd_u64(key,16)),
                   "size":_vd_u64(key,48),"alloc":_vd_u64(key,40)}
                out.append(e)
        best={}
        for e in out:
            old=best.get(e["ref"])
            score=(2 if e["ns"] in (1,3) else 0) + (1 if len(e["name"])>12 else 0)
            if old is None or score>old[0]:
                best[e["ref"]]=(score,e)
        return [e for _,e in best.values()]

    def _dir_entries(self, num):
        if num in self._dir_cache: return self._dir_cache[num]
        rec=self._read_record(num)
        if not rec["dir"]:
            raise VDError("不是目录")
        ents=[]
        a=self._index_root(rec)
        if a:
            v=a["val"]
            ents+=self._parse_index_entries(v,0x10)
        a=self._index_alloc(rec)
        if a:
            total=a.get("real",0) or a.get("alloc",0)
            data=self._stream_bytes(a, limit=min(total, 64*1024*1024))
            blocks=len(data)//self.ib_size
            for i in range(blocks):
                blk=data[i*self.ib_size:(i+1)*self.ib_size]
                if blk[:4]!=b"INDX": continue
                blk=self._fixup(bytearray(blk),b"INDX")
                ents+=self._parse_index_entries(blk,0x18)
        # 去重：同一文件优先 Win32 长名（namespace 1/3），DOS 短名丢弃
        best={}
        for e in ents:
            if e["name"] in (".",".."): continue
            old=best.get(e["ref"])
            score=(2 if e["ns"] in (1,3) else 0) + (1 if len(e["name"])>12 else 0)
            if old is None or score>old[0]:
                best[e["ref"]]=(score,e)
        rows=[e for _,e in best.values()]
        # 真实 XP 镜像常见 $INDEX_ALLOCATION 命名 $I30；解析为空时兜底扫 MFT
        # 只对根目录或确实有索引分配流的目录兜底，避免把空目录也全盘扫一遍
        if not rows and (num == 5 or a):
            rows=self._dir_entries_scan_mft(num)
        self._dir_cache[num]=rows
        return rows

    def _lookup(self, path):
        comps=[p for p in (path.replace("\\","/").split("/") if isinstance(path,str) else path) if p and p!="."]
        num=5
        for comp in comps:
            found=None
            for e in self._dir_entries(num):
                if e["name"].casefold()==comp.casefold():
                    found=e; break
            if not found:
                raise VDError(f"路径不存在：{comp}")
            if not (found["flags"]&0x10000000):
                if comp!=comps[-1]:
                    raise VDError(f"{comp} 不是文件夹")
            num=found["ref"]
        return num

    # ---------- VFS 接口 ----------
    def listdir(self, path=()):
        num=self._lookup(path)
        rows=[]
        for e in self._dir_entries(num):
            isdir=bool(e["flags"]&0x10000000)
            rows.append({"name":e["name"],"is_dir":isdir,
                         "size":0 if isdir else e["size"],
                         "mtime":e["mtime"],"attr":(e["flags"]&0xFF),
                         "raw":{"ref":e["ref"],"seq":e["seq"]}})
        rows.sort(key=lambda x:(not x["is_dir"], x["name"].casefold()))
        return rows

    def read_file(self, path, max_bytes=512*1024*1024):
        num=self._lookup(path)
        rec=self._read_record(num)
        al=self._attr(rec,0x20)
        if al:
            raise VDError("这个文件带 $ATTRIBUTE_LIST，数据分散在扩展记录里，暂不支持读取（先整盘导出用别的工具）")
        a=self._attr(rec,0x80)
        if not a:
            raise VDError("没有 $DATA 数据流")
        if a["flags"] & 0x0001:
            raise VDError("NTFS 压缩文件暂不支持（先解压/导出原盘再用别的工具）")
        if a["flags"] & 0x4000:
            raise VDError("NTFS 加密文件（EFS）读不了")
        if a["res"]:
            return a["val"][:max_bytes]
        if a["real"]>max_bytes:
            raise VDError("文件太大，先导出到本机再处理")
        covered=sum(ve-vs for vs,ve,lcn in a["runs"])
        need=(int(a["real"])+self.cluster_bytes-1)//self.cluster_bytes
        if covered<need:
            raise VDError(f"数据流不完整（runlist 只覆盖 {covered}/{need} 簇，可能带 $ATTRIBUTE_LIST），暂不支持读取")
        return self._read_stream(a,0,int(a["real"]))

    def label(self):
        if self._label_cache is not None:
            return self._label_cache
        try:
            rec=self._read_record(3)
            a=self._attr(rec,0x60)
            if a and a["res"]:
                self._label_cache=a["val"].decode("utf-16-le","replace").rstrip("\x00")
                return self._label_cache
        except Exception:
            pass
        self._label_cache="(无卷标)"
        return self._label_cache

    def _free_clusters(self):
        if self._free_cache is not None:
            return self._free_cache
        self._free_cache=-1
        try:
            rec=self._read_record(6)
            a=self._attr(rec,0x80)
            if not a:
                return -1
            clusters=self.total_sectors//self.spc
            need=(clusters+7)//8
            data=self._stream_bytes(a, limit=need)
            n=int.from_bytes(data,"little")
            used=n.bit_count() if hasattr(n,"bit_count") else bin(n).count("1")
            self._free_cache=max(0, clusters-used)
        except Exception:
            self._free_cache=-1
        return self._free_cache

    def statfs(self):
        cl=self.total_sectors//self.spc if self.spc else 0
        free=self._free_clusters()
        return {"type":"NTFS","cluster":self.cluster_bytes,"clusters":cl,
                "free_clusters":free,"total":cl*self.cluster_bytes,
                "free":free*self.cluster_bytes if free>=0 else -1,
                "label":self.label(),"writable":True,
                "sectors":self.total_sectors,
                "note":"NTFS：可写。覆盖已有文件；新建/删除/改名支持常驻小文件和未用 INDX B 树的小目录"}

    # ---------- 写入：只覆盖已有文件内容（不扩簇、不新建/删除/改名） ----------
    def _write_stream_range(self, attr, offset, data):
        if not data:
            return
        end = offset + len(data)
        runs = attr.get("runs") or []
        cap = max((ve * self.cluster_bytes for vs, ve, lcn in runs), default=0)
        if end > cap:
            raise VDError("数据流没有映射到这么多簇，写不了")
        pos = offset
        for vs, ve, lcn in runs:
            rs = vs * self.cluster_bytes
            re = ve * self.cluster_bytes
            if re <= offset or rs >= end:
                continue
            a = max(offset, rs)
            b = min(end, re)
            if b > a and lcn is not None:
                phys = self.base + lcn * self.cluster_bytes + (a - rs)
                self.img.write_bytes(phys, bytes(data[a - offset:b - offset]))
            pos = max(pos, b)
        if pos < end:
            raise VDError("runlist 有空洞，这段写不进去")

    @staticmethod
    def _align8(v):
        return (v + 7) // 8 * 8

    def _make_resident_attr(self, atype, name, flags, val, aid=1):
        nb = name.encode("utf-16-le") if name else b""
        nlen = len(nb) // 2
        voff = 0x18 + len(nb)
        if nlen:
            voff = self._align8(voff)
        ln = voff + len(val)
        total = self._align8(ln)
        b = bytearray(total)
        struct.pack_into("<I", b, 0, atype)
        struct.pack_into("<I", b, 4, total)
        b[8] = 0
        b[9] = nlen
        struct.pack_into("<H", b, 0x0A, 0x18 if nlen else 0)
        struct.pack_into("<H", b, 0x0C, flags)
        struct.pack_into("<H", b, 0x0E, aid)
        struct.pack_into("<I", b, 0x10, len(val))
        struct.pack_into("<H", b, 0x14, voff)
        if nlen:
            b[0x18:0x18 + len(nb)] = nb
        b[voff:voff + len(val)] = val
        return bytes(b)

    def _rebuild_record(self, raw, target_off, new_attr):
        attr_off = _vd_u16(raw, 0x14)
        used = _vd_u32(raw, 0x18) or len(raw)
        blobs = []
        off = attr_off
        found = False
        guard = 0
        while off + 8 <= min(used, len(raw)) and guard < 256:
            guard += 1
            t = _vd_u32(raw, off)
            n = _vd_u32(raw, off + 4)
            if t in (0, 0xFFFFFFFF) or n < 8 or off + n > len(raw):
                break
            if off == target_off:
                blobs.append(new_attr)
                found = True
            else:
                blobs.append(bytes(raw[off:off + n]))
            off += n
        if not found:
            raise VDError("记录里没找到要替换的属性")
        body = b"".join(blobs)
        if attr_off + len(body) > self.rec_size:
            raise VDError("这条 MFT 记录塞不下新内容（文件太小/记录太满），先导出再改")
        newraw = bytearray(raw)
        newraw[attr_off:] = b"\x00" * (self.rec_size - attr_off)
        newraw[attr_off:attr_off + len(body)] = body
        struct.pack_into("<I", newraw, 0x18, attr_off + len(body))
        return bytes(newraw)

    def _write_record_raw(self, num, raw):
        raw = bytearray(raw)
        uo = _vd_u16(raw, 4)
        uc = _vd_u16(raw, 6)
        if uc < 1 or uo + uc * 2 > len(raw):
            raise VDError("MFT 记录的 USA 头坏了，不敢写")
        usn = bytes(raw[uo:uo + 2])
        for i in range(1, uc):
            raw[uo + i * 2:uo + i * 2 + 2] = raw[i * 512 - 2:i * 512]
        for i in range(1, uc):
            raw[i * 512 - 2:i * 512] = usn
        self._write_stream_range(self.mft_attr, num * self.rec_size, bytes(raw))

    def _patch_sizes(self, raw, rec, size, alloc):
        raw = bytearray(raw)
        for a in rec["attrs"]:
            if a["type"] == 0x30 and a["res"]:
                p = a["off"] + a["voff"]
                struct.pack_into("<Q", raw, p + 40, alloc)
                struct.pack_into("<Q", raw, p + 48, size)
            if a["type"] == 0x80 and not a["res"]:
                struct.pack_into("<Q", raw, a["off"] + 0x30, size)
                struct.pack_into("<Q", raw, a["off"] + 0x38, size)
        return bytes(raw)

    def _rec_size(self, rec):
        a=self._attr(rec,0x30)
        if a and a["res"] and len(a["val"])>=56:
            return _vd_u64(a["val"],48)
        a=self._attr(rec,0x80)
        if a:
            return a.get("real",0)
        return 0

    def _parent_ref(self, rec):
        for a in rec["attrs"]:
            if a["type"] == 0x30 and a["res"]:
                return _vd_u64(a["val"], 0)
        return 0

    def _patch_index_buffer(self, buf, hdr_off, ref, size, alloc):
        ents_off = _vd_u32(buf, hdr_off)
        idx_len = _vd_u32(buf, hdr_off + 4)
        if ents_off <= 0 or ents_off > 0x2000:
            return False
        end = hdr_off + idx_len
        if end <= hdr_off or end > len(buf):
            end = len(buf)
        off = hdr_off + ents_off
        guard = 0
        while off + 0x10 <= end and guard < 4096:
            guard += 1
            rv = _vd_u64(buf, off)
            ln = _vd_u16(buf, off + 8)
            klen = _vd_u16(buf, off + 10)
            if ln < 0x10 or off + ln > end:
                break
            if (rv & 0xFFFFFFFFFFFF) == ref and klen >= 0x42:
                key = off + 0x10
                struct.pack_into("<Q", buf, key + 40, alloc)
                struct.pack_into("<Q", buf, key + 48, size)
                return True
            off += ln
        return False

    @staticmethod
    def _refix(raw):
        uo = _vd_u16(raw, 4)
        uc = _vd_u16(raw, 6)
        usn = bytes(raw[uo:uo + 2])
        for i in range(1, uc):
            raw[uo + i * 2:uo + i * 2 + 2] = raw[i * 512 - 2:i * 512]
        for i in range(1, uc):
            raw[i * 512 - 2:i * 512] = usn

    def _patch_index(self, parent, ref, size, alloc):
        if not parent:
            return
        parent = parent & 0xFFFFFFFFFFFF
        try:
            prec = self._read_record(parent)
        except Exception:
            return
        # 1) 父目录的 $INDEX_ROOT
        a = self._index_root(prec)
        if a and a["res"]:
            raw = bytearray(self._read_record_raw(parent))
            hdr = a["off"] + a["voff"] + 0x10
            if self._patch_index_buffer(raw, hdr, ref, size, alloc):
                self._write_record_raw(parent, raw)
                self._rec_cache.pop(parent, None)
        # 2) 父目录的 $INDEX_ALLOCATION
        a = self._index_alloc(prec)
        if a and not a["res"]:
            data = bytearray(self._stream_bytes(a, limit=min(a.get("real", 0), 64 * 1024 * 1024)))
            ib = self.ib_size
            changed = False
            for i in range(len(data) // ib):
                blk = bytearray(data[i * ib:(i + 1) * ib])
                if blk[:4] != b"INDX":
                    continue
                self._fixup(blk, b"INDX")
                if self._patch_index_buffer(blk, 0x18, ref, size, alloc):
                    self._refix(blk)
                    data[i * ib:(i + 1) * ib] = blk
                    changed = True
            if changed:
                self._write_stream_range(a, 0, bytes(data))

    def write_file(self, path, data, max_bytes=None):
        try:
            num = self._lookup(path)
        except VDError:
            if not self.can_create:
                raise
            return self._create(tuple(path), bytes(data), False)
        rec = self._read_record(num)
        if rec["dir"]:
            raise VDError("这是文件夹，不能当文件写")
        if self._attr(rec, 0x20):
            raise VDError("带 $ATTRIBUTE_LIST 的文件首版写不了")
        a = self._attr(rec, 0x80)
        if not a:
            raise VDError("没有 $DATA 数据流，写不了")
        if a["flags"] & 0x0001:
            raise VDError("NTFS 压缩文件写不了（会破坏压缩单元）")
        if a["flags"] & 0x4000:
            raise VDError("EFS 加密文件写不了")
        raw = bytearray(self._read_record_raw(num))
        if a["res"]:
            new_attr = self._make_resident_attr(a["type"], a["name"], a["flags"], bytes(data))
            newraw = self._rebuild_record(raw, a["off"], new_attr)
            rec2 = self._parse_record(newraw, num)
            newraw = self._patch_sizes(newraw, rec2, len(data), 0)
            self._write_record_raw(num, newraw)
            new_alloc = 0
        else:
            if len(data) > a["alloc"]:
                raise VDError(f"这个文件只分配了 {human_size(a['alloc'])}，写 {human_size(len(data))} 需要扩簇；首版不扩簇，先导出再改")
            self._write_stream_range(a, 0, bytes(data))
            newraw = self._patch_sizes(raw, rec, len(data), a["alloc"])
            self._write_record_raw(num, newraw)
            new_alloc = a["alloc"]
        parent = self._parent_ref(rec) & 0xFFFFFFFFFFFF
        self._patch_index(parent, num, len(data), new_alloc)
        self._rec_cache.pop(num, None)
        if parent:
            self._rec_cache.pop(parent, None)
        self._dir_cache.clear()
    # ---------- 写：新建/删除/改名 ----------
    @staticmethod
    def _now_ft():
        return int(time.time()*10_000_000)+116444736000000000

    def _mft_bitmap_attr(self):
        r0=self._read_record(0)
        b=self._attr(r0,0xB0)
        if not b:
            raise VDError("$MFT 没有 $Bitmap，没法分配 MFT 记录")
        return r0,b

    def _mft_bitmap_bytes(self, b):
        n=min(b["real"] if not b["res"] else len(b["val"]), 8*1024*1024)
        return bytearray(self._stream_bytes(b, limit=n))

    def _write_mft_bitmap(self, b, data):
        if b["res"]:
            raw=self._read_record_raw(0)
            attr=self._make_resident_attr(b["type"], b["name"], b["flags"], bytes(data),
                                           aid=_vd_u16(raw,b["off"]+0x0E))
            newraw=self._rebuild_record(raw,b["off"],attr)
            self._write_record_raw(0,newraw)
        else:
            old=self._stream_bytes(b, limit=len(data))
            if len(old)<len(data):
                old=old+b"\x00"*(len(data)-len(old))
            # 只写变化的字节，避免把整张位图刷一遍
            for i in range(0,len(data),4096):
                chunk=data[i:i+4096]
                if chunk!=old[i:i+len(chunk)]:
                    self._write_stream_range(b,i,bytes(chunk))
        self._rec_cache.pop(0,None)

    def _alloc_mft_record(self):
        r0,b=self._mft_bitmap_attr()
        data=self._mft_bitmap_bytes(b)
        maxrec=self.mft_attr["real"]//self.rec_size
        for i in range(maxrec):
            if not (data[i//8]>>(i%8))&1:
                data[i//8]|=1<<(i%8)
                self._write_mft_bitmap(b,data)
                return i
        raise VDError("$MFT 没有空闲记录了；首版不扩 MFT")

    def _free_mft_record(self,num):
        r0,b=self._mft_bitmap_attr()
        data=self._mft_bitmap_bytes(b)
        if (num//8)>=len(data): return
        data[num//8]&=~(1<<(num%8))
        self._write_mft_bitmap(b,data)

    def _make_fname_key(self,parent_ref,name,size,is_dir,times):
        nb=name.encode("utf-16-le")
        key=bytearray(66+len(nb))
        struct.pack_into("<Q",key,0,parent_ref)
        for i,t in enumerate(times):
            struct.pack_into("<Q",key,8+i*8,int(t))
        struct.pack_into("<Q",key,40,size)
        struct.pack_into("<Q",key,48,size)
        struct.pack_into("<I",key,56,0x10000000 if is_dir else 0x20)
        struct.pack_into("<I",key,60,0)
        key[64]=len(nb)//2; key[65]=1
        key[66:]=nb
        return bytes(key)

    def _make_fname_attr(self,parent_ref,name,size,is_dir,times,aid=1):
        return self._make_resident_attr(0x30,"",0,self._make_fname_key(parent_ref,name,size,is_dir,times),aid)

    def _make_index_entry(self,ref,key):
        n=(16+len(key)+7)//8*8
        b=bytearray(n)
        struct.pack_into("<Q",b,0,ref)
        struct.pack_into("<H",b,8,n)
        struct.pack_into("<H",b,10,len(key))
        struct.pack_into("<H",b,12,0)
        struct.pack_into("<H",b,14,0)
        b[16:16+len(key)]=key
        return bytes(b)

    def _insert_index_alloc(self,al,ref,key):
        """往已有 INDX 叶块里插一条；不扩簇、不分裂，块满就返回 False 走根索引兜底。"""
        if not al or al.get("res"):
            return False
        try:
            data=bytearray(self._stream_bytes(al,limit=min(al.get("real",0),64*1024*1024)))
        except Exception:
            return False
        ib=self.ib_size
        if ib <= 0 or len(data) < ib:
            return False
        name=key[66:66+2*key[64]].decode("utf-16-le","replace")
        ent=self._make_index_entry(ref,key)
        choices=[]
        for i in range(len(data)//ib):
            blk=bytearray(data[i*ib:(i+1)*ib])
            if blk[:4] != b"INDX":
                continue
            try:
                self._fixup(blk,b"INDX")
            except Exception:
                continue
            hdr=0x18
            if hdr+0x10 > len(blk):
                continue
            idx_len=_vd_u32(blk,hdr+4)
            alloc=_vd_u32(blk,hdr+8) or ib
            if idx_len < hdr+0x10 or idx_len > len(blk):
                continue
            ents=self._parse_index_entries(blk,hdr)
            first=ents[0]["name"] if ents else ""
            last=ents[-1]["name"] if ents else ""
            free=alloc-idx_len
            choices.append((i,blk,hdr,idx_len,alloc,free,ents,first,last))
        if not choices:
            return False
        # 优先找名字落在 [first,last] 的叶块；没有就按大小取相邻的叶块。
        target=None
        for c in choices:
            if c[5] >= len(ent) and c[7] and c[7].upper() <= name.upper() <= c[8].upper():
                target=c; break
        if target is None:
            nonempty=[c for c in choices if c[5] >= len(ent) and c[6]]
            if nonempty:
                # 新名字比所有叶块都大 -> 最后一页；比所有都小 -> 第一页
                if name.upper() > max(c[8].upper() for c in nonempty):
                    target=nonempty[-1]
                elif name.upper() < min(c[7].upper() for c in nonempty):
                    target=nonempty[0]
                else:
                    target=next((c for c in nonempty if c[5] >= len(ent)), None)
        if target is None:
            target=next((c for c in choices if c[5] >= len(ent)), None)
        if target is None:
            return False
        i,blk,hdr,idx_len,alloc,free,ents,first,last=target
        # 终止条目通常是 index_length 末尾 16 字节；必须插在终止条目之前
        ins=hdr+idx_len-0x10
        if not ents:
            ins=hdr+_vd_u32(blk,hdr)
        for e in ents:
            if e["name"].upper() > name.upper():
                ins=e["eoff"]; break
        if ins < hdr+0x10 or ins > hdr+idx_len:
            return False
        newblk=blk[:ins]+ent+blk[ins:]
        if len(newblk)>ib:
            del newblk[ib:]
        struct.pack_into("<I",newblk,hdr+4,idx_len+len(ent))
        self._refix(newblk)
        data[i*ib:(i+1)*ib]=newblk
        self._write_stream_range(al,0,bytes(data))
        self._rec_cache.clear(); self._dir_cache.clear()
        return True

    def _remove_index_alloc(self,al,ref,name):
        if not al or al.get("res"):
            return False
        try:
            data=bytearray(self._stream_bytes(al,limit=min(al.get("real",0),64*1024*1024)))
        except Exception:
            return False
        ib=self.ib_size
        for i in range(len(data)//ib):
            blk=bytearray(data[i*ib:(i+1)*ib])
            if blk[:4] != b"INDX":
                continue
            try:
                self._fixup(blk,b"INDX")
            except Exception:
                continue
            hdr=0x18
            ents=self._parse_index_entries(blk,hdr)
            hit=next((e for e in ents
                      if e["ref"]==ref and (name is None or e["name"]==name)),None)
            if not hit:
                continue
            ln=_vd_u16(blk,hit["eoff"]+8)
            del blk[hit["eoff"]:hit["eoff"]+ln]
            blk.extend(b"\x00"*ln)
            if len(blk)>ib:
                del blk[ib:]
            idx_len=_vd_u32(blk,hdr+4)
            struct.pack_into("<I",blk,hdr+4,idx_len-ln)
            self._refix(blk)
            data[i*ib:(i+1)*ib]=blk
            self._write_stream_range(al,0,bytes(data))
            self._rec_cache.clear(); self._dir_cache.clear()
            return True
        return False

    def _add_index_entry(self,parent,ref,key):
        prec=self._read_record(parent)
        al=self._index_alloc(prec)
        if al and self._insert_index_alloc(al,ref,key):
            return
        a=self._index_root(prec)
        if not a or not a["res"]:
            raise VDError("目录没有常驻 $INDEX_ROOT，插不进去")
        raw=bytearray(self._read_record_raw(parent))
        vlen=a["vlen"]
        if a["off"]+a["voff"]+vlen>len(raw):
            raise VDError("目录索引越界")
        val=bytearray(raw[a["off"]+a["voff"]:a["off"]+a["voff"]+vlen])
        if len(val)<0x20:
            raise VDError("目录索引头太短")
        used=_vd_u32(val,0x14)
        if used<0x20 or used>len(val):
            raise VDError("目录索引长度异常")
        ent=self._make_index_entry(ref,key)
        # 按 $FILE_NAME 的 Unicode 大小写不敏感顺序插，保持目录 B 树有序
        name=key[66:66+2*key[64]].decode("utf-16-le","replace")
        ins=used
        for e in self._parse_index_entries(val,0x10):
            if e["name"] in (".",".."):
                continue
            if e["name"].upper() > name.upper():
                ins=e["eoff"]
                break
        # index_length 不含末尾的终止条目；终止条目紧跟在 used 之后
        newval=val[:ins]+ent+val[ins:]
        struct.pack_into("<I",newval,0x14,used+len(ent))
        struct.pack_into("<I",newval,0x18,len(newval)-0x10)
        attr=self._make_resident_attr(0x90,a["name"],a["flags"],bytes(newval),
                                      aid=_vd_u16(raw,a["off"]+0x0E))
        newraw=self._rebuild_record(raw,a["off"],attr)
        self._write_record_raw(parent,newraw)
        self._rec_cache.pop(parent,None); self._dir_cache.clear()

    def _remove_index_entry(self,parent,ref,name):
        prec=self._read_record(parent)
        a=self._index_root(prec)
        if not a or not a["res"]:
            raise VDError("目录没有常驻 $INDEX_ROOT，删不了")
        raw=bytearray(self._read_record_raw(parent))
        val=bytearray(raw[a["off"]+a["voff"]:a["off"]+a["voff"]+a["vlen"]])
        entries=self._parse_index_entries(val,0x10)
        hit=None
        for e in entries:
            if e["ref"]==ref and (name is None or e["name"]==name):
                hit=e; break
        if not hit:
            al=self._index_alloc(prec)
            if al and self._remove_index_alloc(al,ref,name):
                return
            raise VDError("目录索引里找不到这条，删不了")
        ln=_vd_u16(val,hit["eoff"]+8)
        del val[hit["eoff"]:hit["eoff"]+ln]
        used=_vd_u32(val,0x14)
        struct.pack_into("<I",val,0x14,used-ln)
        struct.pack_into("<I",val,0x18,len(val)-0x10)
        attr=self._make_resident_attr(0x90,a["name"],a["flags"],bytes(val),
                                      aid=_vd_u16(raw,a["off"]+0x0E))
        newraw=self._rebuild_record(raw,a["off"],attr)
        self._write_record_raw(parent,newraw)
        self._rec_cache.pop(parent,None); self._dir_cache.clear()

    def _new_record(self,parent_ref,name,data,is_dir,times=None):
        times=times or [self._now_ft()]*4
        size=0 if is_dir else len(data)
        usa_off=0x30
        usa_cnt=self.rec_size//512+1
        attr_off=self._align8(usa_off+usa_cnt*2)
        attrs=[]
        si=bytearray(48)
        for i,t in enumerate(times): struct.pack_into("<Q",si,i*8,int(t))
        struct.pack_into("<I",si,32,0x20)
        attrs.append(self._make_resident_attr(0x10,"",0,bytes(si),aid=0))
        attrs.append(self._make_fname_attr(parent_ref,name,size,is_dir,times,aid=1))
        if is_dir:
            ir=bytearray(0x30)
            struct.pack_into("<I",ir,0,0x30)
            struct.pack_into("<I",ir,4,1)
            struct.pack_into("<I",ir,8,self.ib_size)
            ir[12:15]=b"\x01\x00\x00"
            struct.pack_into("<I",ir,16,0x10)
            struct.pack_into("<I",ir,20,0x20)
            struct.pack_into("<I",ir,24,0x20)
            struct.pack_into("<Q",ir,32,0)
            struct.pack_into("<H",ir,40,16)
            struct.pack_into("<H",ir,42,0)
            struct.pack_into("<H",ir,44,2)
            struct.pack_into("<H",ir,46,0)
            attrs.append(self._make_resident_attr(0x90,"$I30",0,bytes(ir),aid=2))
        else:
            attrs.append(self._make_resident_attr(0x80,"",0,bytes(data),aid=2))
        body=b"".join(attrs)+b"\xff\xff\xff\xff"
        if attr_off+len(body)>self.rec_size:
            raise VDError("新内容太大，一条 1 KB/4 KB 的 $MFT 记录塞不下；首版只建常驻小文件，大文件先导入再改")
        raw=bytearray(self.rec_size)
        raw[0:4]=b"FILE"
        struct.pack_into("<H",raw,4,usa_off)
        struct.pack_into("<H",raw,6,usa_cnt)
        struct.pack_into("<Q",raw,8,0)
        struct.pack_into("<H",raw,0x10,1)
        struct.pack_into("<H",raw,0x12,1)
        struct.pack_into("<H",raw,0x14,attr_off)
        struct.pack_into("<H",raw,0x16,0x03 if is_dir else 0x01)
        struct.pack_into("<I",raw,0x18,attr_off+len(body))
        struct.pack_into("<I",raw,0x1c,self.rec_size)
        struct.pack_into("<Q",raw,0x20,0)
        struct.pack_into("<H",raw,0x28,3)
        raw[attr_off:attr_off+len(body)]=body
        return bytes(raw)

    def _parent_pair(self,parent):
        raw=self._read_record_raw(parent)
        seq=_vd_u16(raw,0x10)
        return parent | (seq<<48)

    def _create(self,path,data,is_dir):
        try:
            self._lookup(path)
            raise VDError("同名项已经存在")
        except VDError as e:
            if "同名项已经存在" in str(e):
                raise
        parent=self._lookup(path[:-1])
        parent_ref=self._parent_pair(parent)
        name=path[-1]
        if not name or "/" in name:
            raise VDError("名字不合法")
        # 先分配 MFT 记录（会改 $MFT 位图）
        num=self._alloc_mft_record()
        try:
            raw=self._new_record(parent_ref,name,data,is_dir)
            self._write_record_raw(num,raw)
            key=self._make_fname_key(parent_ref,name,len(data),is_dir,
                                     [self._now_ft()]*4)
            self._add_index_entry(parent, num|(1<<48), key)
        except Exception:
            try:
                self._free_mft_record(num)
            except Exception:
                pass
            raise
        self._rec_cache.clear(); self._dir_cache.clear()
        return num

    def mkdir(self,path):
        return self._create(tuple(path),b"",True)

    def _wipe_record(self,num,seq=1):
        usa_off=0x30; cnt=self.rec_size//512+1
        attr_off=self._align8(usa_off+cnt*2)
        raw=bytearray(self.rec_size)
        raw[0:4]=b"FILE"
        struct.pack_into("<H",raw,4,usa_off)
        struct.pack_into("<H",raw,6,cnt)
        struct.pack_into("<H",raw,0x10,seq & 0xFFFF)
        struct.pack_into("<H",raw,0x12,1)
        struct.pack_into("<H",raw,0x14,attr_off)
        struct.pack_into("<H",raw,0x16,0)
        struct.pack_into("<I",raw,0x18,attr_off+4)
        struct.pack_into("<I",raw,0x1c,self.rec_size)
        struct.pack_into("<H",raw,0x28,1)
        raw[attr_off:attr_off+4]=b"\xff\xff\xff\xff"
        self._write_record_raw(num,bytes(raw))

    def delete(self,path):
        num=self._lookup(path)
        rec=self._read_record(num)
        parent=self._parent_ref(rec) & 0xFFFFFFFFFFFF
        if not parent:
            raise VDError("根目录删不了")
        self._remove_index_entry(parent,num,path[-1])
        self._free_mft_record(num)
        oldseq=_vd_u16(self._read_record_raw(num),0x10)
        self._wipe_record(num,(oldseq+1)&0xFFFF)
        self._rec_cache.clear(); self._dir_cache.clear()

    def rename(self,src,dst):
        snum=self._lookup(src); dnum=None
        try: dnum=self._lookup(dst)
        except Exception: pass
        if dnum is not None: raise VDError("目标名字已经存在")
        if len(src)!=len(dst) or src[:-1]!=dst[:-1]:
            raise VDError("首版只支持同一目录内改名，跨目录请先导出再导入")
        rec=self._read_record(snum)
        size=self._rec_size(rec)
        parent=self._parent_ref(rec) & 0xFFFFFFFFFFFF
        if not parent: raise VDError("根目录改不了名")
        times=[self._now_ft()]*4
        oldkey=self._make_fname_key(self._parent_pair(parent),src[-1],
                                    size,rec["dir"],times)
        self._remove_index_entry(parent,snum,src[-1])
        try:
            newkey=self._make_fname_key(self._parent_pair(parent),dst[-1],
                                        size,rec["dir"],times)
            self._add_index_entry(parent,snum,newkey)
        except Exception:
            self._add_index_entry(parent,snum,oldkey)
            raise
        # 改记录里的 $FILE_NAME
        a=self._attr(rec,0x30)
        if not a or not a["res"]:
            raise VDError("这条记录没有常驻 $FILE_NAME，改不了名")
        raw=bytearray(self._read_record_raw(snum))
        newattr=self._make_fname_attr(self._parent_pair(parent),dst[-1],
                                      size,rec["dir"],times,
                                      aid=_vd_u16(raw,a["off"]+0x0E))
        newraw=self._rebuild_record(raw,a["off"],newattr)
        self._write_record_raw(snum,newraw)
        self._rec_cache.clear(); self._dir_cache.clear()

    def _ro(self,*a,**k):
        raise VDError("这个 NTFS 操作首版还没做")
    set_attr=_ro
    def flush(self): pass

def ex_ts(v):
    if not v: return 0
    y=1980+((v>>25)&0x7F); m=(v>>21)&0xF or 1; d=(v>>16)&0x1F or 1
    h=(v>>11)&0x1F; mi=(v>>5)&0x3F; s=(v&0x1F)*2
    try: return int(time.mktime((y,m,d,h,mi,s,0,0,-1)))
    except Exception: return 0

class ExFatFS:
    writable=False
    def __init__(self, img, lba0, lba1=None):
        self.img=img; self.base=lba0*512
        self.writable=False
        b=bytes(img.read_bytes(self.base,512))
        if len(b)<512 or b[3:11]!=b"EXFAT   ":
            raise VDError("不是 exFAT 卷")
        self.part_off=_vd_u64(b,64); self.vol_len=_vd_u64(b,72)
        self.fat_off=_vd_u32(b,80); self.fat_len=_vd_u32(b,84)
        self.heap_off=_vd_u32(b,88); self.cluster_count=_vd_u32(b,92)
        self.root_cluster=_vd_u32(b,96)
        self.serial=_vd_u32(b,100)
        self.bps_shift=b[108]; self.spc_shift=b[109]
        if self.bps_shift<9 or self.bps_shift>12: raise VDError(f"exFAT 扇区大小异常：2^{self.bps_shift}")
        if self.spc_shift>25: raise VDError("exFAT 簇大小异常")
        self.bps=1<<self.bps_shift; self.cluster_bytes=1<<(self.bps_shift+self.spc_shift)
        self.spc=1<<self.spc_shift
        if self.cluster_bytes>128*1024: raise VDError("exFAT 簇太大")
        if not self.root_cluster or self.root_cluster<2: raise VDError("exFAT 根目录簇号异常")
        self.bitmap=None
        self._free_cache=None
        self.heap_base=self.base+self.heap_off*self.bps
        self.fat_base=self.base+self.fat_off*self.bps

    def _cluster_off(self, c):
        if c<2 or c>=self.cluster_count+2:
            raise VDError(f"exFAT 簇号越界：{c}")
        return self.heap_base+(c-2)*self.cluster_bytes

    def _fat_next(self, c):
        v=_vd_u32(self.img.read_bytes(self.fat_base+c*4,4),0)
        return v

    def _chain(self, first, limit_bytes=None):
        out=[]; c=first; guard=0
        while 2<=c<self.cluster_count+2 and guard<self.cluster_count+4:
            guard+=1; out.append(c)
            if limit_bytes is not None and len(out)*self.cluster_bytes>=limit_bytes:
                break
            nxt=self._fat_next(c)
            if nxt>=0xFFFFFFF8 or nxt==0: break
            if nxt<2 or nxt>=self.cluster_count+2: break
            c=nxt
        return out

    def _read_chain(self, first, size, nfchain=False):
        if size<=0: return b""
        if nfchain:
            n=(size+self.cluster_bytes-1)//self.cluster_bytes
            chunks=[]
            for i in range(n):
                chunks.append(self.img.read_bytes(self._cluster_off(first+i), self.cluster_bytes))
            return b"".join(chunks)[:size]
        data=bytearray()
        for c in self._chain(first, size):
            data+=self.img.read_bytes(self._cluster_off(c), self.cluster_bytes)
            if len(data)>=size: break
        return bytes(data[:size])

    def _list_raw(self, first):
        # 目录一般不大；最多读 8MB 防跑飞
        data=bytearray()
        for c in self._chain(first, 8*1024*1024):
            data+=self.img.read_bytes(self._cluster_off(c), self.cluster_bytes)
        return bytes(data)

    def _parse_dir(self, data):
        rows=[]; label=None; pos=0
        while pos+32<=len(data):
            t=data[pos]
            if t==0x00: break
            if t==0x83:
                cnt=data[pos+1]
                raw=""
                for i in range(1,cnt+1):
                    seg=data[pos+i*32:pos+(i+1)*32]
                    if seg and seg[0]==0xC1:
                        raw+=seg[2:32].decode("utf-16-le","replace")
                label=raw.rstrip("\x00 ")
                pos+=32*(cnt+1); continue
            if t==0x81:
                bm_first=_vd_u32(data,pos+20); bm_len=_vd_u64(data,pos+24)
                self.bitmap=(bm_first,bm_len)
                pos+=32; continue
            if t!=0x85:
                pos+=32; continue
            cnt=data[pos+1]
            if cnt<2 or cnt>18: pos+=32; continue
            entries=[data[pos+i*32:pos+(i+1)*32] for i in range(cnt+1)]
            if len(entries[0])<32: break
            attr=_vd_u16(entries[0],4)
            ctime=ex_ts(_vd_u32(entries[0],8)); mtime=ex_ts(_vd_u32(entries[0],12))
            stream=entries[1]
            if len(stream)<32 or stream[0]!=0xC0:
                pos+=32*(cnt+1); continue
            sflags=stream[1]; nlen=stream[3]; first_c=_vd_u32(stream,20); dlen=_vd_u64(stream,24)
            name=""
            for e in entries[2:]:
                if e and e[0]==0xC1:
                    name+=e[2:32].decode("utf-16-le","replace")
            name=name[:nlen]
            if name:
                rows.append({"name":name,"is_dir":bool(attr&0x10),
                             "size":0 if attr&0x10 else dlen,
                             "mtime":mtime or ctime,
                             "attr":attr&0xFF,
                             "first":first_c,"nf":bool(sflags&0x02),
                             "dlen":dlen})
            pos+=32*(cnt+1)
        return rows,label

    def _lookup(self, path):
        comps=[p for p in (path.replace("\\","/").split("/") if isinstance(path,str) else path) if p and p!="."]
        first=self.root_cluster
        rows,_=self._parse_dir(self._list_raw(first))
        for i,comp in enumerate(comps):
            hit=None
            for r in rows:
                if r["name"].casefold()==comp.casefold(): hit=r; break
            if not hit: raise VDError(f"路径不存在：{comp}")
            if i<len(comps)-1:
                if not hit["is_dir"]: raise VDError(f"{comp} 不是文件夹")
                rows,_=self._parse_dir(self._list_raw(hit["first"]))
            else:
                return hit
        return {"name":"","is_dir":True,"first":self.root_cluster,"size":0,"nf":False,"dlen":0}

    def listdir(self, path=()):
        if path and list(path):
            node=self._lookup(path)
            if not node["is_dir"]: raise VDError("不是文件夹")
            rows,_=self._parse_dir(self._list_raw(node["first"]))
        else:
            rows,_=self._parse_dir(self._list_raw(self.root_cluster))
        out=[{"name":r["name"],"is_dir":r["is_dir"],"size":r["size"],
              "mtime":r["mtime"],"attr":r["attr"],"raw":r} for r in rows]
        out.sort(key=lambda x:(not x["is_dir"], x["name"].casefold()))
        return out

    def read_file(self, path, max_bytes=512*1024*1024):
        node=self._lookup(path)
        if node["is_dir"]: raise VDError("这是文件夹")
        if node["size"]>max_bytes: raise VDError("文件太大，先导出再处理")
        return self._read_chain(node["first"], node["size"], node["nf"])

    def label(self):
        try:
            allrows=[]; lab=None
            for first in (self.root_cluster,):
                data=self._list_raw(first)
                allrows,lab=self._parse_dir(data)
            return lab or "(无卷标)"
        except Exception:
            return "(无卷标)"

    def _free(self):
        if self._free_cache is not None:
            return self._free_cache
        try:
            if self.bitmap is None:
                self._parse_dir(self._list_raw(self.root_cluster))
            bm=self.bitmap
            data=self._read_chain(bm[0], bm[1])
            total=self.cluster_count
            used=0
            for i in range(total):
                if data[i//8] & (1<<(i%8)):
                    used+=1
            self._free_cache=max(0,total-used)
            return self._free_cache
        except Exception:
            self._free_cache=-1
            return -1

    def statfs(self):
        free=self._free()
        return {"type":"exFAT","cluster":self.cluster_bytes,"clusters":self.cluster_count,
                "free_clusters":free,"total":self.cluster_count*self.cluster_bytes,
                "free":free*self.cluster_bytes if free>=0 else -1,"label":self.label(),
                "writable":False,"sectors":self.vol_len,
                "note":"exFAT 只读：能浏览/看内容/导出，不能改"}

    def _ro(self,*a,**k):
        raise VDError("exFAT 分区是只读模式（能浏览、能导出，不能写）")
    write_file=mkdir=delete=rename=set_attr=_ro
    def flush(self): pass

def iso_ts(d):
    if len(d)<7: return 0
    y=1900+d[0]; mo=d[1] or 1; da=d[2] or 1; h=d[3]; mi=d[4]; s=d[5]
    tz=d[6]; off=(tz-256 if tz>127 else tz)*15*60 if tz!=0 else 0
    try: return int(time.mktime((y,mo,da,h,mi,s,0,0,-1)))-off
    except Exception: return 0

class IsoFS:
    writable=False
    def __init__(self, img, lba0, lba1=None):
        self.img=img; self.base=lba0*512
        self.pvd=None; self.joliet=None; self.lb=2048
        # 在 lba0 往后 64 个 512 扇区里找 CD001（也许 2048 扇区对齐）
        for i in range(16, 80):
            off=self.base+i*2048
            b=bytes(img.read_bytes(off,8))
            if len(b)<8 or b[1:6]!=b"CD001": continue
            typ=b[0]
            if typ==1 and self.pvd is None:
                self.pvd=(off,bytes(img.read_bytes(off,2048)))
            elif typ==2 and self.joliet is None:
                self.joliet=(off,bytes(img.read_bytes(off,2048)))
            elif typ==255:
                break
        if self.pvd is None and self.joliet is None:
            raise VDError("找不到 ISO9660 主卷描述符（CD001）")
        # 优先 Joliet（长中文名）
        self.kind="joliet" if self.joliet else "pvd"
        self.vd_raw=(self.joliet or self.pvd)[1]
        v=self.vd_raw
        if len(v)<2048: raise VDError("卷描述符不完整")
        self.lb=_vd_u16(v,128) or 2048
        if self.lb<512 or self.lb>4096: raise VDError(f"ISO 逻辑块大小异常：{self.lb}")
        self.vol_blocks=_vd_u32(v,80)
        vid=v[40:72]
        if self.kind=="joliet":
            self.vol_id=vid.decode("utf-16-be","replace").strip("\x00 ").strip()
        else:
            self.vol_id=vid.decode("latin-1","replace").strip("\x00 ").strip()
        self.root=self._dir_record(v,156)
        self.root_extent=self.root["extent"][0]; self.root_size=self.root["size"]

    def _dir_record(self, buf, off):
        ln=buf[off]
        if ln<34: raise VDError(f"目录记录长度异常：{ln}")
        ext=_vd_u32(buf,off+2); size=_vd_u32(buf,off+10)
        flags=buf[off+25]
        nl=buf[off+32]
        nm=buf[off+33:off+33+nl]
        su_off=off+33+nl
        if (su_off-off)%2: su_off+=1
        su_end=off+ln
        name=""
        if nl==1 and nm==b"\x00":
            name="."
        elif nl==1 and nm==b"\x01":
            name=".."
        else:
            if self.kind=="joliet":
                name=nm.decode("utf-16-be","replace")
            else:
                name=nm.decode("latin-1","replace")
            name=name.rstrip("\x00")
            if name.endswith(";1"): name=name[:-2]
        # Rock Ridge NM
        rr_name=None
        if su_off<su_end:
            p=su_off
            while p+4<=su_end:
                sig=buf[p:p+2]; ln2=buf[p+2]
                if ln2<3 or p+ln2>su_end: break
                if sig==b"NM" and ln2>=5:
                    fl=buf[p+4]; cont=bool(fl&1)
                    seg=buf[p+5:p+ln2]
                    rr_name=(rr_name or "")+seg.decode("utf-8","replace")
                    if not cont: break
                p+=ln2
        return {"name":name,"rr":rr_name,"extent":[ext],"size":size,"flags":flags,
                "mtime":iso_ts(buf[off+18:off+25])}

    def _read_dir(self, extent, size):
        data=self.img.read_bytes(self.base+extent*self.lb, min(size, 64*1024*1024))
        rows=[]; off=0
        while off<len(data):
            ln=data[off]
            if ln==0:
                # 跳到下一个逻辑块
                off=(off//self.lb+1)*self.lb
                if off>=len(data): break
                continue
            if off+ln>len(data) or ln<34: break
            r=self._dir_record(data, off)
            nm=r["rr"] or r["name"]
            if nm in (".", ".."):
                off+=ln; continue
            if rows and rows[-1].get("_cont") and rows[-1]["base_name"]==nm:
                rows[-1]["extent"]+=r["extent"]; rows[-1]["size"]+=r["size"]
                rows[-1]["_cont"]=bool(r["flags"]&0x80)
            else:
                rows.append({"name":nm,"base_name":nm,"extent":r["extent"],"size":r["size"],
                             "flags":r["flags"],"mtime":r["mtime"],
                             "is_dir":bool(r["flags"]&0x02),"_cont":bool(r["flags"]&0x80)})
            off+=ln
        for r in rows: r.pop("_cont",None); r.pop("base_name",None)
        return rows

    def _entries(self, extent, size):
        return self._read_dir(extent, size)

    def _lookup(self, path):
        comps=[p for p in (path.replace("\\","/").split("/") if isinstance(path,str) else path) if p and p!="."]
        extent=self.root_extent; size=self.root_size
        rows=self._entries(extent,size)
        for i,comp in enumerate(comps):
            hit=None
            for r in rows:
                if r["name"].casefold()==comp.casefold(): hit=r; break
            if not hit: raise VDError(f"路径不存在：{comp}")
            if i<len(comps)-1:
                if not hit["is_dir"]: raise VDError(f"{comp} 不是文件夹")
                extent=hit["extent"][0]; size=hit["size"]
                rows=self._entries(extent,size)
            else:
                return hit
        return {"name":"/","is_dir":True,"extent":[self.root_extent],"size":self.root_size}

    def listdir(self, path=()):
        node=self._lookup(path) if path and list(path) else {"extent":[self.root_extent],"size":self.root_size,"is_dir":True}
        if not node["is_dir"]: raise VDError("不是文件夹")
        rows=self._entries(node["extent"][0], node["size"])
        out=[{"name":r["name"],"is_dir":r["is_dir"],"size":0 if r["is_dir"] else r["size"],
              "mtime":r.get("mtime",0),"attr":0x11 if r["is_dir"] else 0x20,"raw":r} for r in rows]
        out.sort(key=lambda x:(not x["is_dir"], x["name"].casefold()))
        return out

    def read_file(self, path, max_bytes=512*1024*1024):
        node=self._lookup(path)
        if node["is_dir"]: raise VDError("这是文件夹")
        if node["size"]>max_bytes: raise VDError("文件太大，先导出再处理")
        n_ext=len(node["extent"]); remaining=node["size"]; data=b""
        for ext in node["extent"]:
            take=remaining if n_ext==1 else min(remaining, self.lb)
            data+=self.img.read_bytes(self.base+ext*self.lb, take)
            remaining-=take
            if remaining<=0: break
        return data[:node["size"]]

    def label(self):
        return self.vol_id or "(无卷标)"

    def statfs(self):
        total=self.vol_blocks*self.lb
        return {"type":"ISO9660","cluster":self.lb,"clusters":self.vol_blocks,
                "free_clusters":-1,"total":total,"free":-1,"label":self.label(),
                "writable":False,"sectors":self.vol_blocks*self.lb//512,
                "note":"ISO9660 只读镜像：能浏览/看内容/导出，不能改"}

    def _ro(self,*a,**k):
        raise VDError("ISO 镜像是只读的（能浏览、能导出，不能写）")
    write_file=mkdir=delete=rename=set_attr=_ro
    def flush(self): pass

class FatFS:
    """FAT12/16/32 读写驱动（纯用户态，直接改镜像里的扇区，不经过内核挂载）"""

    def __init__(self, img, lba0, lba1=None):
        self.img = img
        self.lba0 = lba0
        self.lba1 = lba1
        self.base = lba0 * VD_SECTOR
        self.writable = bool(img.writable)
        self._bs = img.read_bytes(self.base, 512)
        if len(self._bs) < 512:
            raise VDError("读不到 FAT 引导扇区")
        b = self._bs
        self.bps = _vd_u16(b, 11) or 512
        if self.bps not in (512, 1024, 2048, 4096):
            raise VDError(f"FAT 扇区大小异常：{self.bps}")
        self.spc = b[13] or 1
        self.rsvd = _vd_u16(b, 14)
        self.nfats = b[16] or 2
        self.nroot = _vd_u16(b, 17)
        self.tot16 = _vd_u16(b, 19)
        self.media = b[21]
        self.fatsz16 = _vd_u16(b, 22)
        self.tot32 = _vd_u32(b, 32)
        self.fatsz32 = _vd_u32(b, 36)
        self.root_cluster = _vd_u32(b, 44)
        self.fsinfo_sec = _vd_u16(b, 48)
        self.vol_id = _vd_u32(b, 67)
        self.bpb_label = b[71:82].decode("ascii", "replace").strip()
        total = self.tot16 or self.tot32
        fatsz = self.fatsz16 or self.fatsz32
        if not total or not fatsz or not self.spc:
            raise VDError("FAT 引导扇区字段为 0（BPB 损坏）")
        self.total_sec = total
        self.fatsz = fatsz
        self.root_sec = self.rsvd + self.nfats * fatsz
        self.root_sectors = (self.nroot * 32 + self.bps - 1) // self.bps
        self.data_sec = self.root_sec + self.root_sectors
        self.clusters = (total - self.data_sec) // self.spc
        if self.clusters < 1:
            raise VDError("FAT 数据区大小为 0（BPB 损坏）")
        self.ftype = 12 if self.clusters < 4085 else (16 if self.clusters < 65525 else 32)
        self.cluster_bytes = self.bps * self.spc
        self.bs_off = 0                 # 相对分区起点
        self.fat_start = self.rsvd * self.bps
        self.fat_bytes = fatsz * self.bps
        self.root_off = self.root_sec * self.bps
        self.root_bytes = self.root_sectors * self.bps
        self.data_off = self.data_sec * self.bps
        self._free_count = self._fsinfo_free()
        self._free_delta = 0
        self._next_free = 2

    # ---------- 底层读写（相对分区起点）---------
    def _pread(self, off, n):
        return self.img.read_bytes(self.base + off, n)

    def _pwrite(self, off, data):
        self.img.write_bytes(self.base + off, data)

    def _fsinfo_free(self):
        if self.ftype != 32 or not self.fsinfo_sec:
            return -1
        try:
            s = self._pread(self.fsinfo_sec * self.bps, 512)
        except Exception:
            return -1
        if len(s) < 512 or _vd_u32(s, 0) != 0x41615252 or _vd_u32(s, 484) != 0x61417272:
            return -1
        v = _vd_u32(s, 488)
        return -1 if v > self.clusters else v

    def _fsinfo_write(self):
        if self.ftype != 32 or self._free_count < 0 or not self.fsinfo_sec:
            return
        free = max(0, min(self.clusters, self._free_count + self._free_delta))
        self._free_delta = 0
        self._free_count = free
        try:
            s = bytearray(self._pread(self.fsinfo_sec * self.bps, 512))
            if _vd_u32(s, 0) != 0x41615252:
                return
            struct.pack_into("<I", s, 488, free)
            struct.pack_into("<I", s, 492, self._next_free)
            self._pwrite(self.fsinfo_sec * self.bps, bytes(s))
        except Exception:
            pass

    # ---------- FAT 表 ----------
    def _eoc(self):
        return VD_EOC12 if self.ftype == 12 else (VD_EOC16 if self.ftype == 16 else VD_EOC32)

    def _eoc_mark(self):
        return 0x0FFFFFFF if self.ftype == 32 else (0xFFFF if self.ftype == 16 else 0xFFF)

    def _fat_get(self, c):
        if c < 2:
            return 0
        if self.ftype == 12:
            off = self.fat_start + c + (c // 2)
            v = self._pread(off, 2)
            if len(v) < 2:
                return 0
            x = _vd_u16(v, 0)
            return (x >> 4) if (c & 1) else (x & 0x0FFF)
        if self.ftype == 16:
            v = self._pread(self.fat_start + c * 2, 2)
            return _vd_u16(v, 0) if len(v) == 2 else 0
        v = self._pread(self.fat_start + c * 4, 4)
        return (_vd_u32(v, 0) & 0x0FFFFFFF) if len(v) == 4 else 0

    def _fat_set(self, c, val):
        if c < 2:
            return
        for fi in range(self.nfats):
            base = self.fat_start + fi * self.fat_bytes
            if self.ftype == 12:
                off = base + c + (c // 2)
                v = bytearray(self._pread(off, 2))
                if len(v) < 2:
                    v += b"\x00" * (2 - len(v))
                if c & 1:
                    v[1] = (v[1] & 0x0F) | ((val & 0x0F) << 4)
                    v[0] = (val >> 4) & 0xFF
                else:
                    v[0] = val & 0xFF
                    v[1] = (v[1] & 0xF0) | ((val >> 8) & 0x0F)
                self._pwrite(off, bytes(v))
            elif self.ftype == 16:
                self._pwrite(base + c * 2, struct.pack("<H", val & 0xFFFF))
            else:
                self._pwrite(base + c * 4, struct.pack("<I", val & 0x0FFFFFFF))

    def _chain_of(self, first, limit=None):
        out = []
        c = first
        guard = 0
        maxn = limit if limit is not None else (self.clusters + 2)
        while 2 <= c <= self.clusters + 1 and guard < maxn:
            out.append(c)
            nxt = self._fat_get(c)
            if nxt >= self._eoc() or nxt < 2 or nxt == c:
                break
            c = nxt
            guard += 1
        return out

    def _free_chain(self, first):
        for c in self._chain_of(first):
            self._fat_set(c, 0)
            self._free_delta += 1
            self._next_free = min(self._next_free, c)

    def _alloc_chain(self, n):
        if n <= 0:
            return []
        found = []
        start = max(2, min(self._next_free, self.clusters + 1))
        for cc in list(range(start, self.clusters + 2)) + list(range(2, start)):
            if self._fat_get(cc) == 0:
                found.append(cc)
                if len(found) >= n:
                    break
        if len(found) < n:
            raise VDError(f"镜像里没有足够的空闲簇（要 {n} 个，只找到 {len(found)} 个）")
        for i, cc in enumerate(found):
            self._fat_set(cc, found[i + 1] if i + 1 < len(found) else self._eoc_mark())
        self._free_delta -= n
        self._next_free = found[-1] + 1
        return found

    def _zero_cluster(self, c):
        self._pwrite(self.data_off + (c - 2) * self.cluster_bytes,
                     b"\x00" * self.cluster_bytes)

    def _cluster_off(self, c):
        return self.data_off + (c - 2) * self.cluster_bytes

    # ---------- 目录 ----------
    def _dir_slots(self, cluster):
        out = []
        if cluster == 0 and self.ftype != 32:
            buf = self._pread(self.root_off, self.root_bytes)
            for i in range(0, len(buf) - 31, 32):
                out.append((self.root_off + i, buf[i:i + 32]))
            return out
        for c in self._chain_of(cluster):
            base = self._cluster_off(c)
            buf = self._pread(base, self.cluster_bytes)
            for i in range(0, len(buf) - 31, 32):
                out.append((base + i, buf[i:i + 32]))
        return out

    @staticmethod
    def _fat_epoch(d, t):
        if not d:
            return 0
        y = 1980 + ((d >> 9) & 0x7F)
        mo = (d >> 5) & 0x0F
        da = d & 0x1F
        h = (t >> 11) & 0x1F
        mi = (t >> 5) & 0x3F
        se = (t & 0x1F) * 2
        try:
            return time.mktime((y, mo, da, h, mi, se, 0, 0, -1))
        except (ValueError, OverflowError):
            return 0

    @staticmethod
    def _fat_stamp(ts=None):
        lt = time.localtime(ts if ts else time.time())
        y = max(1980, min(2107, lt.tm_year))
        d = ((y - 1980) << 9) | (lt.tm_mon << 5) | lt.tm_mday
        t = (lt.tm_hour << 11) | (lt.tm_min << 5) | (lt.tm_sec // 2)
        return d, t

    @staticmethod
    def _checksum(short11):
        c = 0
        for ch in short11:
            c = (((c & 1) << 7) + (c >> 1) + ch) & 0xFF
        return c

    def _parse_entries(self, slots):
        ents = []
        lfn = {}
        lfn_start = None
        for idx, (off, raw) in enumerate(slots):
            b0 = raw[0]
            if b0 == 0x00:
                break
            if b0 == 0xE5:
                lfn = {}
                lfn_start = None
                continue
            attr = raw[11]
            if attr == 0x0F:
                if b0 & 0x40:
                    lfn = {}
                    lfn_start = idx
                ordv = b0 & 0x3F
                if 1 <= ordv <= 20:
                    chunk = (raw[1:11] + raw[14:26] + raw[28:32]).decode("utf-16-le", "replace")
                    chunk = "".join(ch for ch in chunk if ord(ch) != 0xFFFF and ch != "\x00")
                    lfn[ordv] = (chunk, raw[13])
                continue
            if attr & 0x08:
                lfn = {}
                lfn_start = None
                continue
            base_s = raw[0:8].decode("ascii", "replace").rstrip()
            ext_s = raw[8:11].decode("ascii", "replace").rstrip()
            short_disp = base_s + ("." + ext_s if ext_s else "")
            if short_disp in (".", ".."):
                lfn = {}
                lfn_start = None
                continue
            disp = short_disp
            if lfn and lfn_start is not None:
                want = self._checksum(raw[0:11])
                if sorted(lfn.keys()) == list(range(1, max(lfn.keys()) + 1)) \
                        and all(cs == want for _o, (_s, cs) in lfn.items()):
                    disp = "".join(lfn[k][0] for k in sorted(lfn.keys()))
                else:
                    lfn = {}
                    lfn_start = None
            if lfn_start is None and (raw[12] & 0x18):
                if raw[12] & 0x08:
                    base_s = base_s.lower()
                if raw[12] & 0x10:
                    ext_s = ext_s.lower()
                disp = base_s + ("." + ext_s if ext_s else "")
            first = _vd_u16(raw, 26)
            if self.ftype == 32:
                first |= _vd_u16(raw, 20) << 16
            nes = {
                "name": disp, "shortname": short_disp, "attr": attr,
                "first": first, "size": _vd_u32(raw, 28),
                "is_dir": bool(attr & 0x10),
                "mtime": self._fat_epoch(_vd_u16(raw, 24), _vd_u16(raw, 22)),
                "idx": idx, "start": lfn_start if lfn_start is not None else idx,
                "off": off, "raw": raw,
            }
            ents.append(nes)
            lfn = {}
            lfn_start = None
        return ents

    def _root_dir(self):
        return self.root_cluster if self.ftype == 32 else 0

    @staticmethod
    def _norm(path):
        if isinstance(path, str):
            path = [p for p in path.replace("\\", "/").split("/") if p and p != "."]
        return tuple(path)

    def _find(self, cluster, name):
        key = name.casefold()
        for e in self._parse_entries(self._dir_slots(cluster)):
            if e["name"].casefold() == key or e["shortname"].casefold() == key:
                return e
        return None

    def _dir_of(self, path):
        cur = self._root_dir()
        for comp in self._norm(path):
            ent = self._find(cur, comp)
            if not ent:
                raise VDError(f"路径不存在：{comp}")
            if not ent["is_dir"]:
                raise VDError(f"不是文件夹：{comp}")
            if not ent["first"]:
                raise VDError(f"文件夹的起始簇是 0：{comp}")
            cur = ent["first"]
        return cur

    def _entry_at(self, path):
        comps = self._norm(path)
        if not comps:
            raise VDError("不能对根目录做这个操作")
        parent = self._dir_of(comps[:-1])
        ent = self._find(parent, comps[-1])
        if not ent:
            raise VDError(f"路径不存在：{comps[-1]}")
        return parent, ent

    def listdir(self, path=()):
        cluster = self._dir_of(path)
        ents = self._parse_entries(self._dir_slots(cluster))
        out = []
        for e in ents:
            out.append({"name": e["name"], "is_dir": e["is_dir"],
                        "size": 0 if e["is_dir"] else e["size"],
                        "mtime": e["mtime"],
                        "attr": e["attr"], "raw": e})
        out.sort(key=lambda x: (not x["is_dir"], x["name"].casefold()))
        return out

    # ---------- 读文件 ----------
    def read_file(self, path, max_bytes=512 * 1024 * 1024):
        _parent, ent = self._entry_at(path)
        if ent["is_dir"]:
            raise VDError("这是文件夹，不能按文件读")
        size = ent["size"]
        if size > max_bytes:
            raise VDError("文件太大，先导出到本机再用别的工具处理")
        if not size:
            return b""
        buf = bytearray()
        for c in self._chain_of(ent["first"]):
            buf += self._pread(self._cluster_off(c), self.cluster_bytes)
            if len(buf) >= size:
                break
        if len(buf) < size:
            raise VDError(f"簇链断了：读到 {len(buf)} 字节，目录项写的是 {size}")
        return bytes(buf[:size])

    def statfs(self):
        free = -1 if self._free_count < 0 else max(0, self._free_count + self._free_delta)
        total = self.clusters * self.cluster_bytes
        freeb = free * self.cluster_bytes if free >= 0 else -1
        return {"type": f"FAT{self.ftype}", "cluster": self.cluster_bytes,
                "clusters": self.clusters, "free_clusters": free,
                "total": total, "free": freeb,
                "label": self.label(), "writable": self.writable,
                "sectors": self.total_sec}

    def label(self):
        try:
            for e in self._parse_entries(self._dir_slots(self._root_dir())):
                pass
        except Exception:
            pass
        if self.bpb_label and self.bpb_label.strip():
            return self.bpb_label
        return "(无卷标)"

    def flush(self):
        self._fsinfo_write()
        self.img.flush()

    # ---------- 写：短名 / LFN ----------
    BAD_CHARS = set('"*/:<>?\\|+,;=[] ')

    def _short_for(self, name, existing):
        base, dot, ext = name.rpartition(".")
        if not dot:
            base, ext = name, ""
        ascii_ok = all(ord(ch) < 128 for ch in name)
        bu, eu = base.upper(), ext.upper()
        ok83 = (ascii_ok and 1 <= len(base) <= 8 and len(ext) <= 3
                and all(ch not in self.BAD_CHARS and ch != "." for ch in base)
                and all(ch not in self.BAD_CHARS and ch != "." for ch in ext))
        if ok83:
            # 全大写 8.3 才不写 LFN；带小写/混合大小写一律补 LFN（Windows 也这么干，兼容性最好）
            need_lfn = not all(ch.isupper() for ch in name if ch.isalpha())
            return (bu.ljust(8) + eu.ljust(3)).encode("ascii"), name, 0, need_lfn
        def clean(x):
            return "".join(ch for ch in x.upper()
                           if 32 <= ord(ch) < 127 and ch not in self.BAD_CHARS)
        stem = clean(base)[:6] or "FILE"
        extc = clean(ext)[:3]
        used = {e.upper() for e in existing}
        for i in range(1, 1000):
            cand = (stem + "~" + str(i))[:8]
            disp = cand + ("." + extc if extc else "")
            if disp.upper() not in used:
                return (cand.ljust(8) + extc.ljust(3)).encode("ascii"), disp, 0, True
        raise VDError("短名实在排不开了（~1…~999 全被占）")

    def _lfn_slots(self, name, short11):
        chk = self._checksum(short11)
        chunks = [name[i:i + 13] for i in range(0, len(name), 13)]
        out = []
        n = len(chunks)
        for k in range(n, 0, -1):
            raw = bytearray(32)
            raw[0] = k | (0x40 if k == n else 0)
            raw[11] = 0x0F
            raw[13] = chk
            u = chunks[k - 1].encode("utf-16-le")
            if len(chunks[k - 1]) < 13:
                u += b"\xff\xff" * (13 - len(chunks[k - 1]))
            u = u[:26]
            raw[1:11] = u[0:10]
            raw[14:26] = u[10:22]
            raw[28:32] = u[22:26]
            out.append(bytes(raw))
        return out

    def _short_slot(self, short11, attr, first, size, ts=None, ntres=0):
        raw = bytearray(32)
        raw[0:11] = short11
        raw[11] = attr
        raw[12] = ntres
        d, t = self._fat_stamp(ts)
        raw[14:16] = struct.pack("<H", t)
        raw[16:18] = struct.pack("<H", d)
        raw[18:20] = struct.pack("<H", d)
        raw[22:24] = struct.pack("<H", t)
        raw[24:26] = struct.pack("<H", d)
        if self.ftype == 32:
            raw[20:22] = struct.pack("<H", (first >> 16) & 0xFFFF)
        raw[26:28] = struct.pack("<H", first & 0xFFFF)
        raw[28:32] = struct.pack("<I", size)
        return bytes(raw)

    def _find_free_run(self, slots, need):
        run = 0
        start = None
        for i, (_off, raw) in enumerate(slots):
            if raw[0] in (0x00, 0xE5):
                if run == 0:
                    start = i
                run += 1
                if run >= need:
                    return start
            else:
                run = 0
                start = None
        return None

    def _extend_dir(self, cluster):
        if cluster == 0 and self.ftype != 32:
            raise VDError("FAT12/16 的根目录是固定 512 项，已经满了")
        last = cluster
        guard = 0
        while guard < self.clusters:
            nxt = self._fat_get(last)
            if nxt >= self._eoc() or nxt < 2:
                break
            last = nxt
            guard += 1
        newc = self._alloc_chain(1)[0]
        self._zero_cluster(newc)
        self._fat_set(last, newc)
        return newc

    def _add_entry(self, cluster, name, attr, first, size, ts=None):
        existing = [e["shortname"] for e in self._parse_entries(self._dir_slots(cluster))]
        if any(e.casefold() == name.casefold() for e in
               (x["name"] for x in self._parse_entries(self._dir_slots(cluster)))):
            raise VDError(f"同名条目已存在：{name}")
        short11, short_disp, ntres, lfn_needed = self._short_for(name, existing)
        slots = self._lfn_slots(name, short11) if lfn_needed else []
        slots.append(self._short_slot(short11, attr, first, size, ts, ntres))
        need = len(slots)
        for attempt in range(3):
            cur = self._dir_slots(cluster)
            pos = self._find_free_run(cur, need)
            if pos is not None:
                break
            if cluster == 0 and self.ftype != 32:
                raise VDError("根目录已满（FAT12/16 固定 512 项）")
            self._extend_dir(cluster)
        else:
            raise VDError("目录扩了三次还是放不下新条目")
        for k, buf in enumerate(slots):
            off = cur[pos + k][0]
            self._pwrite(off, buf)
        return pos

    # ---------- 写文件 / 目录 ----------
    def _patch_short(self, ent, first, size, ts=None):
        raw = bytearray(ent["raw"])
        if self.ftype == 32:
            raw[20:22] = struct.pack("<H", (first >> 16) & 0xFFFF)
        raw[26:28] = struct.pack("<H", first & 0xFFFF)
        raw[28:32] = struct.pack("<I", size)
        d, t = self._fat_stamp(ts)
        raw[22:24] = struct.pack("<H", t)
        raw[24:26] = struct.pack("<H", d)
        self._pwrite(ent["off"], bytes(raw))

    def _drop_entries(self, cluster, ent):
        slots = self._dir_slots(cluster)
        for i in range(ent["start"], ent["idx"] + 1):
            off, raw = slots[i]
            b = bytearray(raw)
            b[0] = 0xE5
            self._pwrite(off, bytes(b))

    def write_file(self, path, data):
        if not self.writable:
            raise VDError("这个镜像是只读的")
        comps = self._norm(path)
        if not comps:
            raise VDError("文件名不能为空")
        name = comps[-1]
        if len(name) > 255:
            raise VDError("文件名超过 255 字符")
        for ch in name:
            if ch in "/\\:*?\"<>|":
                raise VDError(f"文件名里有非法字符：{ch}")
        parent = self._dir_of(comps[:-1])
        ent = self._find(parent, name)
        if ent and ent["is_dir"]:
            raise VDError("同名的是文件夹")
        if len(data) > self.clusters * self.cluster_bytes:
            raise VDError("镜像容量装不下这个文件")
        n = (len(data) + self.cluster_bytes - 1) // self.cluster_bytes
        chain = self._alloc_chain(n) if n else []
        for i, c in enumerate(chain):
            chunk = data[i * self.cluster_bytes:(i + 1) * self.cluster_bytes]
            if len(chunk) < self.cluster_bytes:
                chunk += b"\x00" * (self.cluster_bytes - len(chunk))
            self._pwrite(self._cluster_off(c), chunk)
        first = chain[0] if chain else 0
        if ent:
            if ent["first"]:
                self._free_chain(ent["first"])
            self._patch_short(ent, first, len(data))
        else:
            self._add_entry(parent, name, 0x20, first, len(data))
        self.flush()
        return {"size": len(data), "clusters": n, "first": first}

    def mkdir(self, path):
        if not self.writable:
            raise VDError("这个镜像是只读的")
        comps = self._norm(path)
        if not comps:
            raise VDError("文件夹名不能为空")
        name = comps[-1]
        parent = self._dir_of(comps[:-1])
        if self._find(parent, name):
            raise VDError(f"已经有同名条目：{name}")
        c = self._alloc_chain(1)[0]
        self._zero_cluster(c)
        dot = self._short_slot(b".          ", 0x10, c, 0)
        dotdot_first = parent if parent else 0
        dotdot = self._short_slot(b"..         ", 0x10, dotdot_first, 0)
        baseo = self._cluster_off(c)
        self._pwrite(baseo, dot)
        self._pwrite(baseo + 32, dotdot)
        self._add_entry(parent, name, 0x10, c, 0)
        self.flush()
        return c

    def delete(self, path):
        if not self.writable:
            raise VDError("这个镜像是只读的")
        parent, ent = self._entry_at(path)
        if ent["is_dir"]:
            if self._parse_entries(self._dir_slots(ent["first"])):
                raise VDError("文件夹不是空的，先把里面的东西删掉")
        if ent["first"]:
            self._free_chain(ent["first"])
        self._drop_entries(parent, ent)
        self.flush()

    def set_attr(self, path, attr):
        """改短目录项的 attribute 字节（H/S/R/A 位），公文包要靠这个标 system+hidden"""
        if not self.writable:
            raise VDError("这个镜像是只读的")
        parent, ent = self._entry_at(path)
        slots = self._dir_slots(parent)
        try:
            off, raw = slots[ent["idx"]]
        except (IndexError, TypeError):
            raise VDError("找不到目录项，改不了属性")
        b = bytearray(raw)
        b[11] = int(attr) & 0xFF
        self._pwrite(off, bytes(b))
        self.flush()

    def rename(self, path, newname):
        if not self.writable:
            raise VDError("这个镜像是只读的")
        comps = self._norm(path)
        newname = newname.strip().strip("/")
        if not newname or "/" in newname:
            raise VDError("新名字只能写一段，不能带 /")
        parent, ent = self._entry_at(path)
        if comps[-1].casefold() == newname.casefold():
            return
        if self._find(parent, newname):
            raise VDError(f"新名字已被占用：{newname}")
        self._add_entry(parent, newname, ent["attr"], ent["first"], ent["size"])
        self._drop_entries(parent, ent)
        self.flush()


class ExtFS:
    """ext2/3/4 只读驱动：能浏览、能读文件、能导出；不写（避免写坏日志/扩展树）"""

    def __init__(self, img, lba0, lba1=None):
        self.img = img
        self.lba0 = lba0
        self.base = lba0 * VD_SECTOR
        self.writable = False
        sb = img.read_bytes(self.base + 1024, 1024)
        if len(sb) < 1024 or _vd_u16(sb, 56) != 0xEF53:
            raise VDError("ext 超级块不对")
        self.inodes = _vd_u32(sb, 0)
        self.blocks = _vd_u32(sb, 4)
        self.first_data = _vd_u32(sb, 20)
        self.log_bs = _vd_u32(sb, 24)
        self.bs = 1024 << self.log_bs
        self.bpg = _vd_u32(sb, 32)
        self.ipg = _vd_u32(sb, 40)
        self.rev = _vd_u32(sb, 76)
        self.inode_size = _vd_u16(sb, 88) if self.rev >= 1 else 128
        self.desc_size = _vd_u16(sb, 254) if _vd_u32(sb, 96) & 0x80 else 32
        self.gdt_blk = self.first_data + 1
        self.label = sb[120:136].decode("utf-8", "ignore").strip("\x00 ")
        self._sb = sb

    def _b(self, blk, n=None):
        return self.img.read_bytes(self.base + blk * self.bs,
                                   self.bs if n is None else n)

    def _gdesc(self, g):
        off = self.gdt_blk * self.bs + g * self.desc_size
        d = self.img.read_bytes(self.base + off, self.desc_size)
        itab = _vd_u32(d, 8)
        if self.desc_size >= 64:
            itab |= _vd_u32(d, 40) << 32
        return {"itab": itab}

    def _inode(self, ino):
        if ino < 1 or ino > self.inodes:
            raise VDError(f"inode 越界：{ino}")
        g = (ino - 1) // self.ipg
        idx = (ino - 1) % self.ipg
        itab = self._gdesc(g)["itab"]
        off = itab * self.bs + idx * self.inode_size
        raw = self.img.read_bytes(self.base + off, self.inode_size)
        if len(raw) < 64:
            raise VDError("inode 读不到")
        size = _vd_u32(raw, 4)
        if self.rev >= 1:
            size |= _vd_u32(raw, 108) << 32 if self.inode_size >= 128 else 0
        return {"mode": _vd_u16(raw, 0), "size": size,
                "flags": _vd_u32(raw, 32), "blocks": _vd_u32(raw, 40),
                "raw": raw, "ino": ino}

    def _mode_type(self, ino):
        m = self._inode(ino)["mode"]
        if (m & 0xF000) == 0x4000:
            return "dir"
        return "file"

    def _extent_map(self, inode, max_blocks=None):
        out = {}
        if not (inode["flags"] & 0x80000):
            return None
        raw = inode["raw"]

        def walk(node, base_block, depth_left):
            if len(node) < 12 or _vd_u16(node, 0) != 0xF30A:
                return
            entries = _vd_u16(node, 2)
            depth = _vd_u16(node, 6)
            for i in range(min(entries, 340)):
                off = 12 + i * 12
                if off + 12 > len(node):
                    break
                lblk = _vd_u32(node, off)
                ln = _vd_u16(node, off + 4)
                hi = _vd_u16(node, off + 6)
                lo = _vd_u32(node, off + 8)
                blk = (hi << 32) | lo
                if depth == 0:
                    cnt = ln if ln <= 32768 else (ln - 32768)
                    for k in range(cnt):
                        out[base_block + lblk + k] = blk + k
                else:
                    nb = self._b(blk)
                    walk(nb, base_block + lblk, depth - 1)

        walk(raw[40:40 + 60], 0, 0)
        return out

    def _blockmap(self, inode):
        em = self._extent_map(inode)
        if em is not None:
            return em
        raw = inode["raw"]
        ptrs = [_vd_u32(raw, 40 + i * 4) for i in range(15)]
        m = {}
        n = max(1, inode["size"] // self.bs + 1)
        ppb = self.bs // 4
        for i in range(min(12, n)):
            if ptrs[i]:
                m[i] = ptrs[i]
        if n > 12 and ptrs[12]:
            ind = self._b(ptrs[12])
            for i in range(min(ppb, n - 12)):
                b = _vd_u32(ind, i * 4)
                if b:
                    m[12 + i] = b
        return m

    def read_file(self, path, max_bytes=512 * 1024 * 1024):
        ino = self._lookup(path)
        inode = self._inode(ino)
        if (inode["mode"] & 0xF000) == 0x4000:
            raise VDError("这是文件夹")
        size = inode["size"]
        if size > max_bytes:
            raise VDError("文件太大，先导出")
        bm = self._blockmap(inode)
        buf = bytearray()
        for i in range((size + self.bs - 1) // self.bs):
            blk = bm.get(i, 0)
            buf += self._b(blk) if blk else b"\x00" * self.bs
        return bytes(buf[:size])

    def _lookup(self, path):
        comps = [p for p in (path.replace("\\", "/").split("/") if isinstance(path, str) else path) if p and p != "."]
        ino = 2
        for comp in comps:
            found = None
            for name, kid, is_dir in self._dirlist_raw(ino):
                if name.casefold() == comp.casefold():
                    found = (kid, is_dir)
                    break
            if not found:
                raise VDError(f"路径不存在：{comp}")
            ino = found[0]
        return ino

    def _dirlist_raw(self, ino):
        inode = self._inode(ino)
        bm = self._blockmap(inode)
        out = []
        for i in sorted(bm):
            data = self._b(bm[i])
            off = 0
            while off + 8 <= len(data):
                ent_ino = _vd_u32(data, off)
                rec = _vd_u16(data, off + 4)
                nlen = data[off + 6]
                ftype = data[off + 7]
                if rec < 8 or off + rec > len(data):
                    break
                if ent_ino and nlen:
                    nm = data[off + 8:off + 8 + nlen].decode("utf-8", "replace")
                    if nm not in (".", ".."):
                        out.append((nm, ent_ino, ftype == 2 or (ftype == 0 and False)))
                off += rec
        return out

    def listdir(self, path=()):
        ino = self._lookup(path)
        rows = []
        for nm, kid, is_dir in self._dirlist_raw(ino):
            ino2 = self._inode(kid)
            rows.append({"name": nm, "is_dir": is_dir or (ino2["mode"] & 0xF000) == 0x4000,
                         "size": 0 if is_dir else ino2["size"],
                         "mtime": 0, "attr": 0, "raw": {"ino": kid}})
        rows.sort(key=lambda x: (not x["is_dir"], x["name"].casefold()))
        return rows

    def statfs(self):
        return {"type": "ext2/3/4", "cluster": self.bs, "clusters": self.blocks,
                "free_clusters": -1, "total": self.blocks * self.bs,
                "free": -1, "label": self.label or "(无卷标)",
                "writable": False, "sectors": self.blocks * (self.bs // VD_SECTOR),
                "note": "ext 只读：能浏览/读/导出，不能改（写日志和扩展树太容易写坏）"}

    def write_file(self, path, data):
        raise VDError("ext 分区是只读模式（能浏览、能导出，不能写）")

    def mkdir(self, path):
        raise VDError("ext 分区是只读模式")

    def delete(self, path):
        raise VDError("ext 分区是只读模式")

    def rename(self, path, newname):
        raise VDError("ext 分区是只读模式")

    def set_attr(self, path, attr):
        raise VDError("ext 分区是只读模式")

    def flush(self):
        pass



# ---------------- 压缩包容器：ZIP 读写 / TAR 只读（全部用户态） ----------------
ARC_ZIP_MAGIC = (b"PK\x03\x04", b"PK\x05\x06", b"PK\x07\x08")


def arc_kind(path):
    """按魔数判断压缩包类型：zip / tar / tar.gz / 7z / rar / ''（不是包）"""
    try:
        with open(path, "rb") as f:
            head = f.read(512)
    except OSError:
        return ""
    if head[:4] in ARC_ZIP_MAGIC:
        return "zip"
    if head[:2] == b"\x1f\x8b":
        return "tar.gz"
    if head[257:262] == b"ustar":
        return "tar"
    if head[:6] == b"7z\xbc\xaf\x27\x1c":
        return "7z"
    if head[:4] == b"Rar!":
        return "rar"
    return ""


def open_archive(path):
    """打开压缩包，返回实现了 VFS 接口的对象"""
    k = arc_kind(path)
    if k == "zip":
        return ZipFS(path)
    if k in ("tar", "tar.gz"):
        return TarFS(path)
    if k in ("7z", "rar"):
        raise VDError(f"{k.upper()} 没内置驱动：先 `{k} x` 解出来，或重打包成 zip 再打开")
    raise VDError("不像压缩包（只认 ZIP / TAR / TAR.GZ）")


class ZipFS:
    """ZIP 读写驱动：每次改动重写整个包到临时文件再原子替换（不会写坏原包）"""

    def __init__(self, path):
        self.path = path
        self.writable = bool(os.access(path, os.W_OK))
        self._comment = b""
        self._reload()
        if not self._infos:
            self._comment = b""

    def _reload(self):
        try:
            with zipfile.ZipFile(self.path) as z:
                self._infos = {i.filename: i for i in z.infolist()}
                self._comment = z.comment or b""
        except (zipfile.BadZipFile, OSError, RuntimeError) as e:
            raise VDError(f"ZIP 打不开：{e}")

    # ---------- 名字视图 ----------
    def _dirs(self):
        out = set()
        for n in self._infos:
            base = n.rstrip("/")
            parts = base.split("/")
            for i in range(1, len(parts)):
                out.add("/".join(parts[:i]))
            if n.endswith("/"):
                out.add(base)
        return out

    def _exists(self, name):
        return name in self._infos or name in self._dirs()

    def _kids(self, parent):
        """返回 parent 下一层的 {名字: 是否目录}"""
        kids = {}
        for full in self._infos:
            base = full.rstrip("/")
            if parent:
                if not base.startswith(parent + "/"):
                    continue
                rest = base[len(parent) + 1:]
            else:
                rest = base
            if not rest:
                continue
            first = rest.split("/")[0]
            isdir = ("/" in rest) or full.endswith("/")
            kids[first] = kids.get(first, False) or isdir
        return kids

    def listdir(self, path=()):
        parent = "/".join(path)
        kids = self._kids(parent)
        out = []
        for name, is_dir in kids.items():
            full = (parent + "/" + name) if parent else name
            info = self._infos.get(full)
            size = 0 if is_dir else (info.file_size if info else 0)
            ts = 0
            if info is not None:
                try:
                    ts = time.mktime(tuple(info.date_time) + (0, 0, -1))
                except Exception:
                    ts = 0
            attr = (info.external_attr & 0xFF) if info is not None else 0
            if is_dir:
                attr |= 0x10
            out.append({"name": name, "is_dir": bool(is_dir), "size": size,
                        "mtime": ts, "attr": attr, "raw": None})
        out.sort(key=lambda x: (not x["is_dir"], x["name"].casefold()))
        return out

    def read_file(self, path, max_bytes=512 * 1024 * 1024):
        name = "/".join(path)
        if name in self._dirs():
            raise VDError("这是文件夹，不能按文件读")
        info = self._infos.get(name)
        if info is None:
            raise VDError(f"包里没有：{name}")
        if info.file_size > max_bytes:
            raise VDError("文件太大，先导出到本机再处理")
        try:
            with zipfile.ZipFile(self.path) as z:
                with z.open(info) as f:
                    return f.read()
        except (zipfile.BadZipFile, RuntimeError, OSError, zipfile.LargeZipFile) as e:
            raise VDError(f"读不出来（可能是加密/损坏条目）：{e}")

    # ---------- 重写 ----------
    @staticmethod
    def _stamp(dt):
        if not dt:
            return time.localtime()[:6]
        t = tuple(dt)[:6]
        return t if t[0] >= 1980 else (1980, 1, 1, 0, 0, 0)

    def _rewrite(self, drop=frozenset(), replace=None, add=None,
                 rename=None, attrs=None):
        replace = replace or {}
        rename = rename or {}
        attrs = attrs or {}
        add = add or []
        tmp = self.path + ".vfstmp"
        try:
            with zipfile.ZipFile(self.path) as src:
                with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED,
                                     allowZip64=True) as dst:
                    dst.comment = self._comment
                    iList = src.infolist()
                    last_of = {}
                    for i0, ii in enumerate(iList):
                        last_of[ii.filename] = i0
                    for i0, info in enumerate(iList):
                        fn = info.filename
                        if fn in drop or fn in replace:
                            continue
                        if last_of.get(fn) != i0:
                            continue          # 旧版重复条目：只保留最后一份
                        newfn = rename.get(fn, fn)
                        zi = zipfile.ZipInfo(newfn, self._stamp(info.date_time))
                        zi.compress_type = info.compress_type
                        zi.external_attr = attrs.get(fn, info.external_attr)
                        zi.create_system = info.create_system
                        zi.internal_attr = info.internal_attr
                        zi.comment = info.comment
                        zi.flag_bits |= 0x800
                        with src.open(info) as rf, dst.open(zi, "w") as wf:
                            shutil.copyfileobj(rf, wf, 1 << 16)
                    for it in add:
                        is_dir = bool(it.get("is_dir"))
                        nm = it["name"] + ("/" if is_dir else "")
                        zi = zipfile.ZipInfo(nm, self._stamp(
                            time.localtime(it["mtime"]) if it.get("mtime") else None))
                        zi.create_system = 0
                        ext = it.get("attr") or (0x10 if is_dir else 0x20)
                        if is_dir:
                            ext |= 0x10
                        zi.external_attr = ext
                        zi.compress_type = (zipfile.ZIP_STORED if is_dir
                                            else zipfile.ZIP_DEFLATED)
                        zi.flag_bits |= 0x800
                        if is_dir:
                            dst.writestr(zi, b"")
                        else:
                            with dst.open(zi, "w") as wf:
                                wf.write(it.get("data") or b"")
        except (zipfile.BadZipFile, RuntimeError, OSError, ValueError) as e:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            raise VDError(f"重写 ZIP 失败：{e}")
        try:
            os.chmod(tmp, os.stat(self.path).st_mode & 0o777)
        except OSError:
            pass
        try:
            os.replace(tmp, self.path)
        except OSError as e:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            raise VDError(f"替换 ZIP 失败：{e}")
        self._reload()

    def write_file(self, path, data):
        if not self.writable:
            raise VDError("这个压缩包是只读的（没有写权限）")
        name = "/".join(path).strip("/")
        if not name:
            raise VDError("文件名不能为空")
        if name in self._dirs():
            raise VDError("同名的是文件夹")
        self._rewrite(replace={name: bytes(data)},
                      add=[{"name": name, "data": bytes(data), "attr": 0x20,
                            "mtime": time.time()}])
        return {"size": len(data)}

    def mkdir(self, path):
        if not self.writable:
            raise VDError("这个压缩包是只读的（没有写权限）")
        name = "/".join(path).strip("/")
        if not name:
            raise VDError("文件夹名不能为空")
        if self._exists(name):
            raise VDError(f"已经有同名条目：{name}")
        self._rewrite(add=[{"name": name, "is_dir": True, "attr": 0x10,
                            "mtime": time.time()}])

    def delete(self, path):
        if not self.writable:
            raise VDError("这个压缩包是只读的（没有写权限）")
        name = "/".join(path).strip("/")
        if not name:
            raise VDError("不能删根")
        dirs = self._dirs()
        if name in dirs:
            kids = [n for n in self._infos
                    if n == name + "/" or n.startswith(name + "/")]
            if len(kids) > 1 or (kids and kids[0] != name + "/"):
                raise VDError("文件夹不是空的，先把里面的东西删掉")
            self._rewrite(drop={name + "/", name})
            return
        if name not in self._infos:
            raise VDError(f"包里没有：{name}")
        self._rewrite(drop={name})

    def rename(self, path, newname):
        if not self.writable:
            raise VDError("这个压缩包是只读的（没有写权限）")
        old = "/".join(path).strip("/")
        newname = newname.strip().strip("/")
        if not newname or "/" in newname:
            raise VDError("新名字只能写一段，不能带 /")
        parent = old.rsplit("/", 1)[0] if "/" in old else ""
        new = (parent + "/" + newname) if parent else newname
        if old == new:
            return
        if self._exists(new):
            raise VDError(f"新名字已被占用：{newname}")
        dirs = self._dirs()
        mapping = {}
        if old in dirs:
            for n in self._infos:
                if n == old + "/":
                    mapping[n] = new + "/"
                elif n.startswith(old + "/"):
                    mapping[n] = new + n[len(old):]
            if not mapping:
                self._rewrite(add=[{"name": new, "is_dir": True,
                                    "attr": 0x10, "mtime": time.time()}])
                return
        else:
            if old not in self._infos:
                raise VDError(f"包里没有：{old}")
            mapping[old] = new
        self._rewrite(rename=mapping)

    def set_attr(self, path, attr):
        if not self.writable:
            raise VDError("这个压缩包是只读的（没有写权限）")
        name = "/".join(path).strip("/")
        key = (name + "/") if (name + "/") in self._infos else name
        info = self._infos.get(key)
        if info is not None:
            is_dir = key.endswith("/")
            self._rewrite(attrs={key: attr | (0x10 if is_dir else 0)})
        elif name in self._dirs():
            self._rewrite(add=[{"name": name, "is_dir": True,
                                "attr": attr | 0x10, "mtime": time.time()}])
        else:
            raise VDError(f"包里没有：{name}")

    def statfs(self):
        files = [i for i in self._infos.values() if not i.filename.endswith("/")]
        total = sum(i.file_size for i in files)
        return {"type": "ZIP", "cluster": 0, "clusters": 0,
                "free_clusters": -1, "total": total, "free": -1, "files": len(files),
                "label": self.label(), "writable": self.writable,
                "sectors": 0}

    def label(self):
        return os.path.basename(self.path) or "ZIP"

    def flush(self):
        pass

    def close(self):
        pass


class TarFS:
    """TAR / TAR.GZ 只读驱动（能浏览、能导出，不能写）"""

    def __init__(self, path):
        self.path = path
        self.writable = False
        try:
            self._tf = tarfile.open(path, "r:*")
        except (tarfile.TarError, OSError) as e:
            raise VDError(f"TAR 打不开：{e}")
        self._m = {}
        try:
            for m in self._tf.getmembers():
                nm = m.name.rstrip("/")
                if nm.startswith("./"):
                    nm = nm[2:]
                if nm:
                    self._m[nm] = m
        except (tarfile.TarError, OSError) as e:
            raise VDError(f"TAR 目录读不出来：{e}")

    def _dirs(self):
        out = set()
        for n, m in self._m.items():
            parts = n.split("/")
            for i in range(1, len(parts)):
                out.add("/".join(parts[:i]))
            if m.isdir():
                out.add(n)
        return out

    def listdir(self, path=()):
        parent = "/".join(path)
        dirs = self._dirs()
        kids = {}
        for n, m in self._m.items():
            if parent:
                if not n.startswith(parent + "/"):
                    continue
                rest = n[len(parent) + 1:]
            else:
                rest = n
            if not rest:
                continue
            first = rest.split("/")[0]
            isdir = ("/" in rest) or m.isdir()
            kids[first] = kids.get(first, False) or isdir
        out = []
        for name, is_dir in kids.items():
            full = (parent + "/" + name) if parent else name
            m = self._m.get(full)
            size = 0 if is_dir else (m.size if m else 0)
            ts = m.mtime if m else 0
            out.append({"name": name, "is_dir": bool(is_dir), "size": size,
                        "mtime": ts, "attr": 0x10 if is_dir else 0x20, "raw": None})
        out.sort(key=lambda x: (not x["is_dir"], x["name"].casefold()))
        return out

    def read_file(self, path, max_bytes=512 * 1024 * 1024):
        name = "/".join(path)
        if name in self._dirs():
            raise VDError("这是文件夹，不能按文件读")
        m = self._m.get(name)
        if m is None or not m.isfile():
            raise VDError(f"包里没有这个文件：{name}")
        if m.size > max_bytes:
            raise VDError("文件太大，先导出到本机再处理")
        f = self._tf.extractfile(m)
        if f is None:
            raise VDError("这个条目没有内容（可能是链接/设备）")
        with f:
            return f.read()

    def _ro(self, *a, **kw):
        raise VDError("TAR 压缩包是只读的（要改先解包，或重打包成 zip）")

    write_file = mkdir = delete = rename = set_attr = _ro

    def statfs(self):
        files = [m for m in self._m.values() if m.isfile()]
        return {"type": "TAR", "cluster": 0, "clusters": 0,
                "free_clusters": -1, "total": sum(m.size for m in files), "files": len(files),
                "free": -1, "label": self.label(), "writable": False,
                "sectors": 0}

    def label(self):
        return os.path.basename(self.path) or "TAR"

    def flush(self):
        pass

    def close(self):
        try:
            self._tf.close()
        except Exception:
            pass



# ---------------- 新建文档的“内容模板”（公文包 / VCF） ----------------
BRIEFCASE_CLSID = "{85BBD920-42A0-1069-A2E4-08002B30309D}"


def briefcase_desktop_ini(created=None):
    """Windows 公文包认的 desktop.ini：CLSID + [Briefcase] Database 文件名"""
    created = created or datetime.now()
    return ("[.ShellClassInfo]\r\n"
            f"CLSID={BRIEFCASE_CLSID}\r\n"
            "ConfirmFileOp=0\r\n"
            "RunWizard=0\r\n"
            "[Briefcase]\r\n"
            "Database=Briefcase Database\r\n").encode("ascii")


def briefcase_db(created=None):
    """'Briefcase Database' 的占位库：DDSH 四字符码 + 可读清单（Explorer 会按需重写）"""
    created = created or datetime.now()
    txt = ("[FileShredder Briefcase]\r\n"
           "Version=1\r\n"
           f"Created={created.strftime('%Y-%m-%d %H:%M:%S')}\r\n"
           "SyncMode=Manual\r\n"
           "Items=0\r\n")
    return b"DDSH\x00\x00\x00\x00" + txt.encode("utf-8")


def vcard_text(name="新建联系人", created=None):
    """vCard 3.0，CRLF 换行；字段留空方便编辑器里直接填"""
    created = created or datetime.now()
    rev = created.strftime("%Y%m%dT%H%M%SZ")
    body = ("BEGIN:VCARD\r\n"
            "VERSION:3.0\r\n"
            f"N:;{name};;;\r\n"
            f"FN:{name}\r\n"
            "ORG:\r\n"
            "TEL;TYPE=CELL:\r\n"
            "TEL;TYPE=WORK:\r\n"
            "EMAIL;TYPE=INTERNET:\r\n"
            "ADR;TYPE=HOME:;;;;;;\r\n"
            "NOTE:由 FileShredder 创建，填完字段保存即可\r\n"
            f"REV:{rev}\r\n"
            "END:VCARD\r\n")
    return body.encode("utf-8")


def tui_main(stdscr):
    curses.curs_set(0)
    # raw()：让 ^C / ^X / ^V / ^F 这些控制字符进到读键逻辑，
    # 而不是被内核当成 SIGINT。curses 退出时 endwin 会自动还原终端。
    try:
        curses.raw()
    except curses.error:
        pass
    stdscr.keypad(False)
    curses.mousemask(curses.ALL_MOUSE_EVENTS)
    try:
        if curses.has_colors():
            curses.start_color()
            try:
                curses.use_default_colors()
                bgc = -1
            except curses.error:
                bgc = curses.COLOR_BLACK
            for k, fg in enumerate((curses.COLOR_GREEN, curses.COLOR_YELLOW,
                                    curses.COLOR_CYAN, curses.COLOR_MAGENTA,
                                    curses.COLOR_RED, curses.COLOR_CYAN)):
                curses.init_pair(41 + k, fg, bgc)
            # 柱面图 7 档色阶（对齐 DiskGenius 坏道检测图例：优秀…损坏）
            try:
                has256 = curses.COLORS >= 256
            except curses.error:
                has256 = False
            if has256:
                for k, fg in enumerate((45, 46, 100, 226, 214, 202, 160)):
                    curses.init_pair(47 + k, fg, bgc)   # 47 优秀 … 53 损坏
                curses.init_pair(54, 39, bgc)           # 已修复
                curses.init_pair(55, 244, bgc)          # 未检测
            else:
                for k, fg in enumerate((curses.COLOR_CYAN, curses.COLOR_GREEN,
                                        curses.COLOR_GREEN, curses.COLOR_YELLOW,
                                        curses.COLOR_YELLOW, curses.COLOR_RED,
                                        curses.COLOR_RED)):
                    curses.init_pair(47 + k, fg, bgc)
                curses.init_pair(54, curses.COLOR_BLUE, bgc)
                curses.init_pair(55, curses.COLOR_WHITE, bgc)
            # 56：PDF 的 Adobe「A」——Acrobat 红（#D70000）画在背景色上
            if has256:
                curses.init_pair(56, 160, bgc)
            else:
                curses.init_pair(56, curses.COLOR_RED, bgc)
    except curses.error:
        pass
    # 56 号色对（Acrobat 红）只在支持颜色时有效；没颜色就退回加粗白三角
    try:
        pdf_badge_attr = (curses.color_pair(56) | curses.A_BOLD
                          if curses.has_colors() else curses.A_BOLD)
    except Exception:
        pdf_badge_attr = curses.A_BOLD
    sys.stdout.write("\x1b[?1006h")
    sys.stdout.flush()

    global USE_SYSTEM_SHRED
    USE_SYSTEM_SHRED = bool(PREFS.get("use_system_shred", True))

    # 启动目录策略：default=默认路径 / argv=命令行指定 / cwd=当前目录 / last=上次运行目录
    start_mode = PREFS.get("start_mode", "last")
    if start_mode not in START_MODES:
        start_mode = "default"
    seed_dir, seed_src = pick_start_dir(start_mode, START_DIR)
    current_pwd = os.path.abspath(seed_dir or DEFAULT_START_DIR)
    old_pwd = current_pwd

    original_scan_entries = []
    scan_entries = []
    cursor_idx = 0
    selected_set = set()
    view_offset = 0
    search_mode = False
    search_keyword = ""
    search_matches = []
    current_match_idx = 0

    MODE_LIST = "list"
    MODE_PREVIEW = "preview"
    MODE_CONFIRM1 = "confirm1"
    MODE_CONFIRM2 = "confirm2"
    MODE_SHREDDING = "shredding"
    MODE_CMDLINE = "cmdline"
    MODE_ABOUT = "about"
    MODE_PREFS = "prefs"
    MODE_PREFS_EDIT = "prefs_edit"
    MODE_CONFIG = "config"
    MODE_CONFIG_EDIT = "config_edit"
    MODE_PICK = "pick"          # 通用选择菜单（补全多候选 / 历史多匹配）
    MODE_FIND = "find"          # Ctrl+F 递归搜索：输入关键词
    MODE_FIND_RES = "findres"   # 搜索结果列表
    MODE_PROPS = "props"        # Alt+Enter 属性面板
    MODE_HELP = "help"          # ? 键位帮助
    MODE_MENU = "menu"          # 菜单栏（File/Edit/View/Window/Help）
    MODE_FOLDOPTS = "foldopts"  # 文件夹显示选项
    MODE_TABNAME = "tabname"    # 重命名当前标签页
    MODE_RENAME = "rename"      # F2：重命名光标项
    MODE_MKDIR = "mkdir"        # Ctrl+N：新建文件夹
    MODE_ROOT = "root"          # Root 菜单页：磁盘 → 磁盘检测（坏块/坏扇区）
    MODE_DISK = "disk"          # 磁盘检测页：柱面图 + 扫描 + 修复
    MODE_DISKLIST = "disklist"  # 坏道清单页：跳转到某个坏道所在柱面
    MODE_PARTMNGR = "partmngr"  # 分区设备管理页
    MODE_PARTFORM = "partform"  # 分区操作表单（创建/改名/改大小/写MBR/换表类型）
    MODE_PARTEXEC = "partexec"  # 分区操作确认 + 执行 + 输出
    MODE_SECWIPE = "secwipe"    # 清除扇区数据 / 擦除空闲空间（格式化扇区·格式化空闲区）
    MODE_XCOPY = "xcopy"        # 磁盘数据：磁盘/分区/镜像 复制（Ghost 式）
    MODE_CLAMSCAN = "clamscan"  # Edit ▸ 使用 ClamAV 扫描（选中文件夹）
    MODE_XFER = "xfer"          # 大复制/移动：扫描 + 进度窗口
    MODE_TOOLDLG = "tooldlg"    # Tools 小弹窗（GoTTY / File Browser 启动参数）
    MODE_SERVICES = "services"  # Tools 运行中的服务列表（可停止）
    MODE_TOOLPICK = "toolpick"  # Tools 弹窗里 TAB 打开的「搜索程序 / 浏览文件夹」
    MODE_OPENWITH = "openwith"      # 打开方式选择框
    MODE_OPENSEARCH = "opesearch"   # 「其他…」：搜索本机程序
    MODE_APPBROWSE = "appbrowse"    # 「在我的 Linux 上查找软件」：目录浏览选二进制
    MODE_VFSLOAD = "vfsload"        # 加载虚拟硬盘：输入镜像路径
    MODE_VFSPICK = "vfspick"        # 选分区
    MODE_VFS = "vfs"                # 镜像里的文件系统浏览/编辑
    MODE_VFSNAME = "vfsname"        # 新建文件/文件夹、改名、从本机导入
    MODE_VFSVIEW = "vfsview"        # 镜像内文件内容查看
    MODE_VFSMENU = "vfsmenu"        # 虚拟文件系统的 File 菜单
    MODE_VFSPROPS = "vfsprops"      # 镜像内条目属性
    MODE_VFSOPEN = "vfsopen"        # 镜像内文件用外部程序打开（临时解压后写回）
    MODE_VFSAUDIO = "vfsaudio"      # 镜像内音频：TUI 音乐播放器（封面/ID3/进度/倍速/音量）
    MODE_PROPS_EDIT = "props_edit"     # 属性面板里按 I：选择要改的字段
    MODE_PROPS_ENTRY = "props_entry"   # 改某个字段的输入框
    mode = MODE_LIST

    prefs_cursor = 0
    prefs_edit_buffer = ""
    prefs_edit_cur = 0
    settings_note = ""
    cfg_cursor = 0
    cfg_edit_buffer = ""
    cfg_edit_cur = 0
    cfg_note = ""

    cmd_buffer = ""
    cmd_cur = 0
    cmd_error = ""
    cmd_note = ""
    cmd_search_mode = False      # Ctrl+R 反向搜索态
    cmd_search_q = ""            # 搜索关键词（增量输入）
    cmd_search_pos = None        # 当前命中的 hist_list 下标
    cmd_search_matches = []      # 当前关键词的全部命中（新→旧，hist 下标）
    cmd_search_sel = 0           # 菜单里选中的第几项

    pick_items = []              # [(显示文本, 选中后写入的值)]
    pick_sel = 0
    pick_title = ""
    pick_ctx = ""                # complete / hist
    pick_prefix = ""             # 选完拼回 cmd_buffer 的前缀

    clip_mode = ""               # "" / "copy" / "cut"
    clip_items = []              # 内部剪贴板（绝对路径）
    find_query = ""
    find_cur = 0
    find_hits = []
    find_sel = 0
    find_note = ""
    find_scope_idx = 0           # 搜索范围：名称 / 名称+路径 / 文件内容
    prop_text = []
    prop_title = ""
    prop_off = 0
    prop_path = ""               # 当前属性面板对应的单个路径（多选时为空）
    prop_edit_idx = 0            # 编辑时选中的字段
    prop_edit_buf = ""           # 字段输入框内容
    prop_cur = len(prop_edit_buf)
    prop_cur = 0                 # 输入框光标位置
    prop_msg = ""                # 属性编辑页提示
    tabs = [None]                # 标签页快照（None 表示当前页还没落盘）
    tab_idx = 0                  # 当前标签页下标
    menu_idx = 0                 # 菜单栏当前展开的菜单
    menu_sel = 0                 # 菜单里选中的条目
    tab_boxes = []               # 底部标签栏每格的可点击区间 (x1,x2,idx,kind)
    ow_items = []                # 打开方式候选 (label, argv|None, wait/browse)
    ow_sel = 0
    ow_off = 0                   # 打开方式列表的滚动偏移（光标越界时窗口跟着走）
    os_off = 0                   # 程序搜索结果列表的滚动偏移
    ab_off = 0                   # 二进制浏览列表的滚动偏移
    ow_path = ""                 # 打开方式的目标文件（第一个）
    ow_targets = []              # 批量打开时的全部目标
    ow_note = ""
    ab_path = "/usr/bin"         # 「在我的 Linux 上查找软件」当前目录
    ab_entries = []              # 该目录的条目
    ab_sel = 0
    ab_note = ""
    ab_prefix = ""               # 字母跳转前缀
    ow_filter = ""               # 「其他…」程序搜索关键词
    ow_cur = 0                   # 搜索框光标
    ow_prog_sel = 0              # 搜索结果里选第几行
    tab_name_buf = ""            # 标签页重命名输入框
    tab_name_cur = 0
    rename_target = ""           # F2 的目标全路径
    rename_buf = ""              # F2 输入框（空=不改）
    rename_cur = 0
    rename_note = ""
    mkdir_buf = ""               # Ctrl+N 输入框
    mkdir_cur = 0
    mkdir_note = ""
    delete_mode = "shred"        # shred=覆写粉碎 / unlink=彻底删除（不覆写）
    # ---- Root / 磁盘检测（线程共享状态，统一放 dict 里）----
    DK = {
        "disks": [], "parts": [], "disk_idx": 0, "part_idx": 0,
        "state": "idle",          # idle / running / done / stopped / error
        "cells": [],              # 每格(柱面)状态: 0 未检测 1 优秀 … 7 损坏 8 已修复
        "ncells": 0, "span": 1, "total": 0, "off": 0,
        "bad": 0, "ok": 0, "bad_offsets": [],   # [(cell, off)]
        "sel_cell": 0, "speed": 0, "t0": 0.0, "elapsed": 0.0,
        "note": "", "msg": "", "confirm": False, "stop": False,
        "block": 1024 * 1024, "levels": (0, 0), "root_sel": 0, "root_sub": 0,
        "cyl0": None, "cyl1": None,          # 检测范围（柱面格号，None=全盘）
        "rng_start": 0,                      # 本次扫描的起始字节
        "root_item": 0,                      # 三级菜单光标
        "pt_label": "", "pt_parts": [], "pt_msg": "",   # 分区表缓存
        "list_sel": 0, "list_off": 0,        # 坏道清单页
    }
    foldopts_idx = 0             # 显示选项页当前行
    foldopts_note = ""           # 显示选项页提示
    nav_hist = [current_pwd]     # 目录历史（浏览器式）
    nav_idx = 0
    nav_moving = False
    nav_seen = current_pwd
    all_selected_entries = []
    total_file_list = []
    total_file_count = 0
    current_global_idx = 0
    current_file_generator = None
    current_file_status = ""
    current_file_pct = 0

    status_msg = ""
    dirty = True

    # ===== Shredder shell history：家目录文件 + 内存合流 =====
    hist_list = load_history()
    cmd_hist_idx = len(hist_list)   # == len(hist_list) 表示正在编辑新命令
    cmd_draft = ""                  # 进入历史浏览前暂存的草稿

    btn_defs = [
        ("[Quit]", "quit"),
        ("[SelectAll]", "sel_all"),
        ("[ClearSel]", "clear_sel"),
        ("[Confirm]", "confirm"),
    ]
    key_reader = RawKeyReader()

    def put(y, x, text, attr=0, maxcols=None):
        h, w = stdscr.getmaxyx()
        if y < 0 or y >= h or x < 0 or x >= w:
            return
        if maxcols is None:
            maxcols = w - x - 1
        try:
            stdscr.addstr(y, x, clip(text, max(maxcols, 0)), attr)
        except curses.error:
            pass

    def list_window(sel, total, rows, prev):
        """把光标滚动成"窗口跟着走"：返回新的首行下标，保证 sel 落在可见区里。

        之前打开方式/程序搜索列表直接把所有条目从固定行往下画，
        超出屏幕的行被 put() 静默丢弃 —— 光标一滚到底就"看不见了"。
        """
        rows = max(1, int(rows))
        total = max(0, int(total))
        if total <= rows:
            return 0
        off = min(max(0, int(prev)), total - rows)
        sel = min(max(0, int(sel)), total - 1)
        if sel < off:
            off = sel
        elif sel >= off + rows:
            off = sel - rows + 1
        return off

    def list_range_hint(off, count, total):
        """右上角的 [首-末/总] 区间提示"""
        if total <= 0:
            return ""
        return f"[{off + 1}-{off + count}/{total}]"

    def put_input(y, x, prefix, buf, cur, suffix="", attr=0):
        """渲染一行输入框，光标位置画反色块（在末尾时画反色空格）"""
        cur = input_cursor(buf, cur)
        head = prefix + buf[:cur]
        under = buf[cur:cur + 1] or " "
        tail = buf[cur + 1:] + suffix
        put(y, x, head, attr)
        cx = x + text_width(head)
        put(y, cx, under, attr | curses.A_REVERSE)
        if tail:
            put(y, cx + 1, tail, attr)

    def pick_geo(title, items, sel):
        h, w = stdscr.getmaxyx()
        return compute_pick_geo(title, items, sel, h, w)

    def render_pick(title, items, sel, hint="↑↓选择 · ENTER确认 · ESC取消"):
        """居中弹出菜单：标题 + 竖排候选，当前项反色"""
        top, left, boxw, shown, off = pick_geo(title, items, sel)
        inner_w = boxw - 2
        put(top, left, "┌" + "─" * inner_w + "┐", curses.A_BOLD)
        ttl = " " + clip(title, inner_w - 9) + f"  共{len(items)}项"
        put(top + 1, left, "│", curses.A_BOLD)
        put(top + 1, left + 1, clip(ttl, inner_w), curses.A_BOLD, maxcols=inner_w)
        put(top + 1, left + boxw - 1, "│", curses.A_BOLD)
        put(top + 2, left, "├" + "─" * inner_w + "┤", curses.A_BOLD)
        for i in range(shown):
            idx = off + i
            row = top + 3 + i
            put(row, left, "│", curses.A_BOLD)
            if idx < len(items):
                mark = "▶ " if idx == sel else "  "
                line = clip(mark + items[idx][0], inner_w)
                padn = inner_w - text_width(line)
                attr = curses.A_REVERSE if idx == sel else curses.A_NORMAL
                put(row, left + 1, line + " " * max(0, padn), attr, maxcols=inner_w)
            else:
                put(row, left + 1, " " * inner_w, 0, maxcols=inner_w)
            put(row, left + boxw - 1, "│", curses.A_BOLD)
        put(top + 3 + shown, left, "└" + "─" * inner_w + "┘", curses.A_BOLD)
        hnow, wnow = stdscr.getmaxyx()
        hint_row = min(top + 4 + shown, hnow - 2)
        put(hint_row, left, clip(hint, wnow - left - 1), curses.A_DIM)
        if off > 0:
            put(top + 3, left + boxw - 1, "▲", curses.A_BOLD)
        if off + shown < len(items):
            put(top + 3 + shown - 1, left + boxw - 1, "▼", curses.A_BOLD)

    def set_status(msg):
        nonlocal status_msg, dirty
        status_msg = msg
        dirty = True

    def remember_dir():
        """把当前目录写入 last_dir，供“上次运行目录”模式下次使用"""
        try:
            if PREFS.get("last_dir") != current_pwd:
                PREFS["last_dir"] = current_pwd
                save_prefs()
        except Exception:
            pass

    def reload_prefs_from_disk():
        """按 R 键：丢弃内存中的值，重新从 JSON 读回（不改变当前所在目录）"""
        global USE_SYSTEM_SHRED
        PREFS.clear()
        PREFS.update(load_prefs())
        USE_SYSTEM_SHRED = bool(PREFS.get("use_system_shred", True))
        return True

    CMD_CANDIDATES = [
        "cd", "select", "history", "history-clear", "hist",
        "find", "props", "copy", "cut", "paste", "back", "fwd",
        "about", "about:about", "about:preferences", "about:config",
        "preferences", "prefs", "settings",
        "tab", "menu", "dirprops", "opts", "range", "badlist", "root",
        "gotty", "filebrowser", "services", "term",
    ]

    def path_complete(arg):
        return complete_path(arg, current_pwd)

    def open_pick(title, items, ctx, prefix=""):
        """弹出选择菜单（ctx: complete=补全后回命令行）"""
        nonlocal mode, pick_items, pick_sel, pick_title, pick_ctx, pick_prefix, dirty
        pick_items = items
        pick_sel = 0
        pick_title = title
        pick_ctx = ctx
        pick_prefix = prefix
        mode = MODE_PICK
        dirty = True

    def do_complete():
        """Tab 键：先补命令名，cd 的参数走路径补全；多候选弹菜单选"""
        nonlocal cmd_buffer, cmd_cur, cmd_note, dirty
        buf = cmd_buffer
        if " " not in buf:
            cands = [c for c in CMD_CANDIDATES if c.startswith(buf.lower()) or c.startswith(buf)]
            if not cands:
                cmd_note = f"无命令补全: {buf}"
            elif len(cands) == 1:
                cmd_buffer = cands[0] + " "
                cmd_cur = len(cmd_buffer)
                cmd_note = f"补全 → {cands[0]}"
            else:
                common = os.path.commonprefix(cands)
                if len(common) > len(buf):
                    cmd_buffer = common
                    cmd_cur = len(cmd_buffer)
                cmd_note = ""
                open_pick("命令补全", [(c, c + " ") for c in cands], "complete", "")
            dirty = True
            return

        head, _, arg = buf.partition(" ")
        if head.strip().lower() != "cd":
            cmd_note = f"只有 cd 的路径支持 Tab 补全（当前: {head.strip()}）"
            dirty = True
            return
        newarg, items, msg = path_complete(arg)
        if newarg is not None:
            cmd_buffer = head + " " + newarg
            cmd_cur = len(cmd_buffer)
        if len(items) > 1:
            cmd_note = ""
            open_pick(f"路径补全: {arg or '/'}", items, "complete", head + " ")
        else:
            cmd_note = msg
        dirty = True

    def cycle_start_mode(step):
        """在 4 种启动路径策略之间循环（default / argv / cwd / last）"""
        cur = PREFS.get("start_mode", "last")
        if cur not in START_MODES:
            cur = "default"
        PREFS["start_mode"] = START_MODES[(START_MODES.index(cur) + step) % len(START_MODES)]
        save_prefs()

    def scan_dir(path):
        """返回 (entries, err)。目录不可用/已镂空时 err 非空，绝不抛异常。"""
        entries = []
        parent_path = os.path.dirname(path.rstrip("/")) or "/"
        entries.append({"path": parent_path, "name": ".. (GO UP)",
                        "is_dir": True, "is_parent_link": True})
        show_hidden = bool(PREFS.get("show_hidden", False))
        # 只统计真正要显示的列：大小/时间/权限/类型/按大小排序时才 stat，
        # 其余情况靠 scandir 的 d_type（零 syscall），6000+ 条也不会卡
        need_stat = (bool(PREFS.get("show_size")) or bool(PREFS.get("show_mtime"))
                     or bool(PREFS.get("show_perm")) or bool(PREFS.get("show_type"))
                     or PREFS.get("sort_key") in ("size", "mtime"))
        try:
            with os.scandir(path) as it:
                for de in it:
                    name = de.name
                    if not show_hidden and name.startswith("."):
                        continue
                    fullp = de.path
                    try:
                        is_dir = de.is_dir(follow_symlinks=False)
                        if de.is_symlink() and not is_dir:
                            is_dir = os.path.isdir(fullp)   # 指向目录的软链按目录算
                        st = de.stat(follow_symlinks=False) if need_stat else None
                    except OSError:
                        continue                          # 幽灵条目（扫描瞬间被删）
                    ent = {"path": fullp, "name": name, "is_dir": bool(is_dir),
                           "is_parent_link": False}
                    if st is not None:
                        ent["size"] = st.st_size
                        ent["mtime"] = st.st_mtime
                        ent["mode"] = st.st_mode
                    else:
                        ent["size"] = 0
                        ent["mtime"] = 0
                        ent["mode"] = None
                    entries.append(ent)
        except FileNotFoundError:
            return None, "路径不存在（可能已被删除或移动）"
        except NotADirectoryError:
            return None, "目标不是文件夹"
        except PermissionError:
            return None, "无权限访问该目录"
        except OSError as e:
            return None, f"无法访问（{getattr(e, 'strerror', None) or e}）"

        parent = entries[0]
        return sort_entries(entries, parent), ""

    def smart_refresh():
        """DG 的「智能刷新」：先比快照，没变化就不动光标；变了按文件名找回原位置"""
        nonlocal cursor_idx, view_offset, scan_entries, original_scan_entries, dirty
        snap = [(e.get("name"), e.get("mtime"), e.get("size"), bool(e.get("is_dir")))
                for e in scan_entries]
        keep = ""
        try:
            keep = scan_entries[cursor_idx]["name"]
        except (IndexError, KeyError):
            keep = ""
        rescan_directory()
        snap2 = [(e.get("name"), e.get("mtime"), e.get("size"), bool(e.get("is_dir")))
                 for e in scan_entries]
        if snap2 == snap:
            set_status("智能刷新：没有变化（不重画、光标不动）")
            return
        if keep:
            for i, e in enumerate(scan_entries):
                if e.get("name") == keep:
                    cursor_idx = i
                    break
        view_offset = max(0, min(view_offset, max(0, len(scan_entries) - 1)))
        set_status(f"智能刷新：发现变化（{len(snap2)} 项，光标跟名字留在原处）")
        dirty = True

    def rescan_directory():
        nonlocal original_scan_entries, scan_entries, cursor_idx, view_offset
        nonlocal current_pwd, status_msg, dirty

        # ① 当前目录镂空检测：逐级向上找最近可用目录
        fallback_from = None
        p = current_pwd
        guard = 0
        while not os.path.isdir(p) and guard < 256:
            if fallback_from is None:
                fallback_from = p
            parent = os.path.dirname(p.rstrip("/")) or "/"
            if parent == p:
                break
            p = parent
            guard += 1

        if not os.path.isdir(p):
            current_pwd = "/"
            original_scan_entries.clear()
            original_scan_entries.append({"path": "/", "name": ".. (GO UP)",
                                          "is_dir": True, "is_parent_link": True})
            scan_entries = original_scan_entries.copy()
            cursor_idx = 0
            view_offset = 0
            selected_set.clear()
            set_status(f"路径不存在: {fallback_from or current_pwd}")
            remember_dir()
            return

        rollback_note = ""
        if p != current_pwd:
            rollback_note = f"原路径已不存在: {fallback_from}"
            current_pwd = p

        # ② 扫描目录
        entries, err = scan_dir(current_pwd)
        if entries is None:
            parent = os.path.dirname(current_pwd.rstrip("/")) or "/"
            if parent != current_pwd and os.path.isdir(parent):
                current_pwd = parent
                entries, err = scan_dir(current_pwd)
                if entries is not None:
                    rollback_note = (rollback_note + "；" if rollback_note else "") + \
                                    f"{err} → 已回退到 {current_pwd}"
            if entries is None:
                current_pwd = "/"
                original_scan_entries.clear()
                original_scan_entries.append({"path": "/", "name": ".. (GO UP)",
                                              "is_dir": True, "is_parent_link": True})
                scan_entries = original_scan_entries.copy()
                cursor_idx = 0
                view_offset = 0
                selected_set.clear()
                set_status(f"{err}；已回到根目录")
                remember_dir()
                return

        original_scan_entries.clear()
        original_scan_entries.extend(entries)
        scan_entries = original_scan_entries.copy()
        cursor_idx = 0
        view_offset = 0
        selected_set.clear()
        if rollback_note:
            set_status(rollback_note)
        else:
            status_msg = ""
        dirty = True
        remember_dir()

    def safe_enter_dir(target):
        """进入目录前先做镂空检测，失败只提示不崩溃"""
        nonlocal current_pwd, old_pwd, status_msg, dirty
        if not target:
            set_status("路径为空，无法进入")
            return False
        if not os.path.exists(target):
            set_status(f"文件夹不存在或已被删除: {target}")
            return False
        if not os.path.isdir(target):
            set_status(f"目标不是文件夹: {target}")
            return False
        try:
            os.listdir(target)
        except PermissionError:
            set_status(f"无权限访问: {target}")
            return False
        except OSError as e:
            set_status(f"无法访问: {target}（{getattr(e, 'strerror', None) or e}）")
            return False
        old_pwd = current_pwd
        current_pwd = target
        status_msg = ""
        rescan_directory()
        return True

    # ============ 文件管理器操作：目标 / 剪贴板 / 目录历史 / 搜索 / 属性 ============
    KEY_HELP = [
        ("↑ ↓ / 滚轮", "移动光标；命令行里翻历史；打开方式/程序搜索/选二进制列表会跟着滚动"),
        ("F2", "重命名光标所在的一项（输入框留空=取消）"),
        ("Ctrl+N / File ▸ 新建 ▶", "文件夹（Ctrl+Shift+N 同码）/ 文本文档（建完直接进 $EDITOR）/ 公文包（CLSID + Briefcase Database）/ VCF 联系人"),
        ("Shift+Delete", "彻底删除选中项：不覆写内容，只移除目录项（仍要过两级确认）"),
        ("Root 菜单（Alt+D）", "磁盘 → 磁盘检测（坏块/坏扇区）：D 选磁盘 P 选分区 ENTER 扫描 CTRL+ENTER/R 修复 ESC 停止"),
        ("镜像 / 压缩包（不挂载）", "列表里选中 .img/.vmdk/.vhd/.zip/.tar 后 Alt+D → 打开选中项（不用输路径）：FAT 可写；NTFS 可写（覆盖已有文件 + 新建/删除/改名常驻小文件）；exFAT/ISO9660/ext 只读；ZIP 可写、TAR 只读；页内 m 建夹 t 文本文档 k 公文包 v 名片"),
        ("SPACE / 点击行", "勾选 / 取消勾选"),
        ("ENTER", "目录=进入；文件=预览后走粉碎流程"),
        ("BACKSPACE", "把选中项直接送进粉碎确认（仍是两级确认）"),
        ("Ctrl+C", "复制选中项到内部剪贴板"),
        ("Ctrl+V", "粘贴；超过 1500 个文件或 20 MB 会弹传输窗口：p 暂停 / x 取消 / m 最小化 / F8 恢复"),
        ("Ctrl+X", "剪切选中项"),
        ("传输动画", "复制=两个文件图标从中间分开；移动=一个文件图标沿轨道滑到另一边"),
        ("传输窗口鼠标", "暂停/继续、取消、最小化、底部方块按钮都可点击；最小化后的底栏徽标点击可恢复"),
        ("Ctrl+V", "把剪贴板粘贴到当前目录（同名自动加 (1)）"),
        ("View → 文件夹显示选项", "显示隐藏的文件·文件夹·驱动器 / 隐藏已知扩展名 / 文件夹优先 / 排序 / 大小·日期·权限列"),
        ("Ctrl+F 搜索（TAB 换范围）", "名称（支持 * ? 通配）→ 名称+路径 → 文件内容，涵盖隐藏项与子目录"),
        ("ALT+R 打开方式", "对选中项列出本机已装程序（批量：多选后一起打开）；「其他…」输名字搜本机程序；「在我的 Linux 上查找软件…」浏览文件系统手动挑二进制"),
        ("ALT+T / ALT+C", "重命名当前标签页（也可 :tab rename 名字）/ 切换标签色彩标记"),
        ("标签栏 ×", "点 × 关闭该标签页；右键标签切换颜色；[+] 新建"),
        ("M / ALT+F..H", "打开菜单栏 File/Edit/View/Window/Help（←→ 换菜单，↑↓ 选项）"),
        ("Ctrl+T / Ctrl+W", "新建标签页 / 关闭当前标签页"),
        ("ALT+1..9", "切换到第 N 个标签页（也可点底部标签栏 / [+]）"),
        ("ALT+← / ALT+BS", "返回上一个目录（可多级回退）"),
        ("ALT+→", "前进到下一个目录"),
        ("Ctrl+F", "当前文件夹内递归搜索名字"),
        ("ALT+ENTER", "查看选中项属性（大小/权限/时间/inode）"),
        ("I（属性页内）", "编辑属性：名称/权限/修改时间（输入框留空=不改，老值显示在上方；/sdcard 上权限位改不了属正常）"),
        ("←→ / HOME / END", "输入框内移动光标；DEL 删除光标右侧字符"),
        ("/", "当前目录内快速筛选（不递归，n/N 跳匹配）"),
        ("Tab", "命令行补全（命令名 / cd 路径，多候选弹菜单）"),
        ("Ctrl+R / :hist", "反向搜索历史命令"),
        (":", "命令行：cd / select / hist / about:preferences"),
        ("R", "设置页与原表里：从磁盘重载配置"),
        ("?", "本帮助"),
        ("q", "退出程序"),
    ]

    def target_entries():
        """选中项优先；未选中则取光标项 -> (entries, err)"""
        ents = []
        if selected_set:
            for i in sorted(selected_set):
                if 0 <= i < len(original_scan_entries):
                    e = original_scan_entries[i]
                    if not e.get("is_parent_link"):
                        ents.append(e)
        elif scan_entries:
            e = scan_entries[min(cursor_idx, len(scan_entries) - 1)]
            if e.get("is_parent_link"):
                return [], "光标停在 “..” 上：先勾选项目或进入子目录"
            ents.append(e)
        if not ents:
            return [], "没有可操作的项（先勾选文件或目录）"
        return ents, ""

    def clipboard_mark(kind):
        nonlocal clip_mode, clip_items, dirty
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        clip_mode = kind
        clip_items = [e["path"] for e in ents]
        names = ", ".join(os.path.basename(p.rstrip("/")) for p in clip_items[:3])
        if len(clip_items) > 3:
            names += f" …(+{len(clip_items) - 3})"
        set_status(f"📋 已{'复制' if kind == 'copy' else '剪切'} {len(clip_items)} 项: {names}"
                   f"  → Ctrl+V 粘到当前目录")
        dirty = True

    def clipboard_paste():
        nonlocal clip_mode, clip_items, dirty, mode
        if not clip_items:
            set_status("剪贴板为空：先用 Ctrl+C 复制或 Ctrl+X 剪切")
            dirty = True
            return
        mode_now = clip_mode or "copy"
        if XFER.get("active"):
            set_status("已有一个复制/移动在后台跑：先 F8 打开窗口处理完再粘")
            dirty = True
            return
        paths_for_xfer = list(clip_items)
        if mode_now == "cut":
            paths_for_xfer = [p for p in paths_for_xfer
                              if os.path.dirname(p.rstrip("/")) != current_pwd.rstrip("/")]
        paths_for_xfer = [p for p in paths_for_xfer
                          if not (os.path.isdir(p) and not os.path.islink(p)
                                  and (current_pwd.rstrip("/") + "/").startswith(p.rstrip("/") + "/"))]
        if not paths_for_xfer:
            set_status("源与目标同一目录，或要粘到自身子目录：跳过")
            dirty = True
            return
        big, n0, b0 = transfer_precheck(paths_for_xfer)
        if big:
            job_kind = "move" if mode_now == "cut" else "copy"
            XFER.update({
                "active": True, "phase": "scan", "kind": job_kind,
                "paths": list(paths_for_xfer), "dest": current_pwd,
                "scan_files": n0, "scan_bytes": b0,
                "total_files": 0, "total_bytes": 0,
                "done_files": 0, "done_bytes": 0, "speed": 0.0, "eta": 0,
                "current": "", "paused": False, "cancel": False,
                "minimized": False, "msg": "", "errors": [],
                "t0": time.time(), "painted": time.time(), "notified": False,
                "_sp_t": time.time(), "_sp_b": 0,
            })
            threading.Thread(target=transfer_worker, args=(XFER,), daemon=True).start()
            mode = MODE_XFER
            dirty = True
            return
        ok, errs, skipped = 0, [], 0
        for src in list(clip_items):
            if not os.path.lexists(src):
                errs.append(f"{os.path.basename(src)}: 源已不存在")
                continue
            sdir = os.path.dirname(src.rstrip("/"))
            if mode_now == "cut" and sdir == current_pwd.rstrip("/"):
                skipped += 1
                continue
            if os.path.isdir(src) and not os.path.islink(src):
                base = src.rstrip("/") + "/"
                if (current_pwd.rstrip("/") + "/").startswith(base):
                    errs.append(f"{os.path.basename(src)}: 不能粘到它自身或子目录里")
                    continue
            if mode_now == "cut":
                tgt, e = move_path(src, current_pwd)
                
            else:
                tgt, e = copy_path(src, current_pwd)
            if e:
                errs.append(e)
            else:
                ok += 1
                if mode_now == "cut":
                    try:
                        clip_items.remove(src)
                    except ValueError:
                        pass
        if mode_now == "cut" and not clip_items:
            clip_mode = ""
        rescan_directory()
        verb = "移动" if mode_now == "cut" else "复制"
        msg = f"已{verb} {ok} 项 → {current_pwd}"
        if skipped:
            msg += f"，跳过 {skipped} 项（源与目标同一目录）"
        if errs:
            msg += "；失败: " + "；".join(errs[:2]) + (f" 等 {len(errs)} 项" if len(errs) > 2 else "")
        set_status(msg)
        dirty = True

    def nav_jump(step):
        """ALT+← / ALT+→：按目录历史前进后退"""
        nonlocal current_pwd, old_pwd, nav_idx, nav_moving, nav_seen, nav_hist, dirty
        if not nav_hist:
            return
        new = nav_idx + step
        while 0 <= new < len(nav_hist) and not os.path.isdir(nav_hist[new]):
            set_status(f"历史里的目录已不存在，跳过: {nav_hist[new]}")
            nav_hist.pop(new)
            if step < 0 and nav_idx > new:
                nav_idx -= 1
            if not (0 <= new < len(nav_hist)):
                return
        if not (0 <= new < len(nav_hist)):
            set_status("已经是第一个目录了" if step < 0 else "已经是最后一个目录了")
            dirty = True
            return
        nav_moving = True
        nav_idx = new
        old_pwd = current_pwd
        current_pwd = nav_hist[new]
        rescan_directory()
        nav_moving = False
        nav_seen = current_pwd
        set_status(f"{'← 返回' if step < 0 else '→ 前进'}: {current_pwd}  "
                   f"[{nav_idx + 1}/{len(nav_hist)}]")
        dirty = True

    def run_find():
        nonlocal find_hits, find_sel, find_note, mode, dirty
        q = find_query.strip()
        scope = FIND_SCOPES[max(0, min(len(FIND_SCOPES) - 1, find_scope_idx))]
        if not q:
            find_note = "请输入关键词（支持中文、* ? 通配、不区分大小写）"
            dirty = True
            return
        hits, scanned, truncated = folder_find(current_pwd, q, scope=scope)
        find_hits = hits
        find_sel = 0
        find_note = f"[{scope}] 「{q}」命中 {len(hits)} 项 / 扫描 {scanned} 项"
        if truncated:
            find_note += "（已达 800 上限，结果可能不全）"
        mode = MODE_FIND_RES
        dirty = True

    def find_window(max_lines):
        """搜索结果的滚动起点（保证 find_sel 可见）"""
        if not find_hits or max_lines < 1:
            return 0
        off = max(0, find_sel - max_lines + 1)
        return min(off, max(0, len(find_hits) - max_lines))

    def goto_find_hit(hit):
        nonlocal cursor_idx, view_offset, mode, dirty
        p = hit["path"]
        target = p if hit["is_dir"] else (os.path.dirname(p) or "/")
        if not safe_enter_dir(target):
            return
        mode = MODE_LIST
        found = False
        for i, e in enumerate(scan_entries):
            if e["path"] == p:
                cursor_idx = i
                selected_set.add(i)
                _scroll_to(i)
                found = True
                break
        if hit["is_dir"]:
            set_status(f"已进入目录: {p}")
        elif found:
            set_status(f"已定位并勾选: {os.path.basename(p)}")
        else:
            set_status(f"已进入 {target}，但目标已被移走")
        dirty = True

    def current_targets():
        ents, err = target_entries()
        if err:
            return [], err
        ents = [e for e in ents if not e.get("is_parent_link")]
        if not ents:
            return [], "请先选中一个文件/目录"
        return [e["path"] for e in ents], ""

    def resolve_default_open(paths):
        """默认程序：先查类型关联 → 系统默认(termux-open/xdg-open) → 打开方式第一项
        返回 (显示名, argv 模板(不含目标), 是否等待)"""
        if not paths:
            return "", [], True
        p0 = paths[0]
        ext = assoc_ext_of(p0)
        a0 = assoc_load().get(ext) if ext else None
        if a0 and a0.get("argv"):
            return (os.path.basename(a0["argv"][0]),
                    [str(x) for x in a0["argv"]], bool(a0.get("wait", True)))
        for b in ("termux-open", "xdg-open"):
            if shutil.which(b):
                return b, [b], False
        choices, _e = open_with_choices(paths)
        for item in choices:
            if item[1] and item[2] not in ("browse", "browse_bin"):
                tmpl = [str(x) for x in item[1]]
                if tmpl and tmpl[-1] == p0:
                    tmpl = tmpl[:-1]
                return (item[0], tmpl, bool(item[2]))
        return "", [], True

    def menu_open_label():
        """菜单里「打开（程序名）」——名字跟着当前选中项的类型走"""
        try:
            paths, _err = current_targets()
        except Exception:
            paths = []
        name, _argv, _wait = resolve_default_open(paths)
        return f"打开（{name}）" if name else "打开（无可用程序）"

    def run_default_open():
        nonlocal ow_targets, ow_path, mode, dirty
        paths, err = current_targets()
        if err:
            set_status(err)
            return
        name, argv_t, wait = resolve_default_open(paths)
        if not argv_t:
            set_status("没有可用的默认程序，用 Alt+R 打开方式挑一个")
            return
        ow_targets = paths
        ow_path = paths[0]
        set_status(f"正在用「{name}」打开 {len(paths)} 项…")
        dirty = True
        launch_program(argv_t, wait)

    def open_adv_open():
        """Tools → 高级打开方式：目标=当前选中项，程序自己挑，参数自己写"""
        nonlocal ow_targets, ow_path, ow_note
        paths, err = current_targets()
        if err:
            set_status(err)
            return
        ow_targets = paths
        ow_path = paths[0]
        ow_note = (f"{len(paths)} 项" if len(paths) > 1
                   else os.path.basename(paths[0].rstrip("/")) or paths[0])
        open_tool_dialog("advopen")

    def adv_open_run(vals):
        """按弹窗里的程序 + 参数去开选中的目标；{} 逐个替换成目标路径"""
        nonlocal mode, dirty
        prog_s = vals.get("prog", "").strip()
        if not prog_s:
            TD["note"] = "程序不能空（TAB 可浏览）"
            return
        try:
            head = shlex.split(prog_s)
        except ValueError as e:
            TD["note"] = f"程序那行解析失败: {e}"
            return
        if not head:
            TD["note"] = "程序那行是空的"
            return
        binp = head[0]
        if os.path.sep in binp:
            if not os.path.exists(binp):
                TD["note"] = f"程序不存在: {binp}"
                return
        elif not shutil.which(binp):
            TD["note"] = f"PATH 里找不到 {binp}"
            return
        try:
            args = shlex.split(vals.get("argstr", "").strip())
        except ValueError as e:
            TD["note"] = f"参数解析失败: {e}"
            return
        wd = vals.get("cwd", "").strip() or current_pwd
        if not os.path.isdir(wd):
            TD["note"] = f"工作目录不存在: {wd}"
            return
        wait = vals.get("wait", "y").strip().lower() not in (
            "n", "no", "0", "否", "不", "false")
        tgts = ow_targets or ([ow_path] if ow_path else [])
        if not tgts:
            TD["note"] = "先回到列表选中要打开的文件/目录"
            return
        if any("{}" in a for a in args):
            mode = MODE_LIST
            dirty = True
            for t in tgts:
                one = [a.replace("{}", t) for a in (head[1:] + args)]
                launch_program([binp] + one, wait, cwd=wd, tgts=[t],
                               append_targets=False)
        else:
            mode = MODE_LIST
            dirty = True
            launch_program([binp] + head[1:] + args, wait, cwd=wd, tgts=tgts)

    def open_openwith():
        nonlocal ow_items, ow_sel, ow_targets, ow_path, ow_note, mode, dirty
        paths, err = current_targets()
        if err:
            set_status(err)
            return
        ow_targets = paths
        ow_path = paths[0]
        ow_items, _ext = open_with_choices(paths)
        ow_sel = 0
        if len(paths) == 1:
            ow_note = "目标: " + (os.path.basename(paths[0].rstrip("/")) or paths[0])
        else:
            first = os.path.basename(paths[0].rstrip("/"))
            ow_note = f"批量：{len(paths)} 项（{first} 等）"
        mode = MODE_OPENWITH
        dirty = True

    def open_prog_search():
        """「其他…」：程序搜索框（输入即筛选）"""
        nonlocal ow_filter, ow_cur, ow_prog_sel, mode, dirty
        ow_filter = ""
        ow_cur = 0
        ow_prog_sel = 0
        system_programs()          # 首次扫描后缓存
        mode = MODE_OPENSEARCH
        dirty = True

    def filtered_programs():
        progs = system_programs()
        q = ow_filter.strip().lower()
        if not q:
            return progs
        return [(n, p) for (n, p) in progs if q in n.lower()]

    def open_app_browse():
        nonlocal ab_path, ab_entries, ab_sel, ab_note, ab_prefix, mode, dirty
        base = os.environ.get("PREFIX") or ""
        cand = os.path.join(base, "bin") if base else ""
        if cand and os.path.isdir(cand):        # Termux: $PREFIX/bin（所有 pkg 都在这）
            ab_path = cand
        elif os.path.isdir("/usr/bin"):
            ab_path = "/usr/bin"
        elif os.path.isdir("/usr/local/bin"):
            ab_path = "/usr/local/bin"
        else:
            ab_path = "/"
        ab_prefix = ""
        ab_note = "选中可执行文件（带 * 的）按 ENTER，就用它打开目标"
        reload_app_browse(0)
        mode = MODE_APPBROWSE
        dirty = True

    def reload_app_browse(keep_sel=0):
        nonlocal ab_entries, ab_sel, ab_note, dirty
        ab_entries, err = browse_entries(ab_path)
        if ab_entries:
            ab_sel = max(0, min(keep_sel, len(ab_entries) - 1))
        else:
            ab_sel = 0
        if err:
            ab_note = err
        dirty = True

    def app_browse_enter():
        nonlocal ab_path, ab_note, dirty
        if not ab_entries:
            return
        nm, full, is_dir, is_exec = ab_entries[ab_sel]
        if is_dir:
            ab_path = full
            reload_app_browse(0)
            ab_note = f"进入 {full}"
            return
        if not is_exec:
            ab_note = f"「{nm}」没有可执行权限（chmod +x 后再试）"
            dirty = True
            return
        set_status(f"正在用「{nm}」打开…")
        dirty = True
        launch_program([full], True)

    def app_browse_up():
        nonlocal ab_path, ab_note
        parent = os.path.dirname(ab_path.rstrip("/")) or "/"
        if parent and parent != ab_path:
            ab_path = parent
            reload_app_browse(0)
            ab_note = f"回到 {parent}"

    def app_browse_jump(ch):
        nonlocal ab_prefix, ab_sel, ab_note, dirty
        ab_prefix += ch
        hit = None
        for i, ent in enumerate(ab_entries):
            if ent[0].lower().startswith(ab_prefix.lower()):
                hit = i
                break
        if hit is None:
            ab_note = f"没有以「{ab_prefix}」开头的项"
        else:
            ab_sel = hit
            ab_note = f"跳到「{ab_entries[hit][0]}」"
        dirty = True

    def launch_program(prefix, wait_it=True, cwd=None, tgts=None,
                       append_targets=True):
        """用 prefix（[程序, 固定参数...]）打开 targets（默认当前选中项）"""
        nonlocal mode, dirty
        targets = tgts or ow_targets or [ow_path]
        if not prefix:
            return
        prog_name = os.path.basename(prefix[0])
        if not wait_it:
            # 交给系统/图形界面（termux-open、xdg-open、am start）：不等待、不接管终端
            # 批量时逐个文件分别拉起（这类程序通常一次只吃一个路径）
            fails = 0
            for t in targets:
                try:
                    subprocess.Popen(list(prefix) + ([t] if append_targets else []),
                                     stdin=subprocess.DEVNULL,
                                     stdout=subprocess.DEVNULL,
                                     stderr=subprocess.DEVNULL,
                                     start_new_session=True,
                                     cwd=(cwd or None))
                except (OSError, ValueError):
                    fails += 1
            if fails:
                set_status(f"批量打开：{fails}/{len(targets)} 项启动失败")
            else:
                set_status(f"已交给「{prog_name}」打开 {len(targets)} 项")
            mode = MODE_LIST
            dirty = True
            return
        argv = list(prefix) + (list(targets) if append_targets else [])
        # 交出终端：endwin 恢复 cooked 模式，让 less/nano/mpv 正常接管
        try:
            curses.def_prog_mode()
            curses.endwin()
        except curses.error:
            pass
        rc = 0
        try:
            sys.stdout.write("\x1b[?1006l\x1b[?1000l\x1b[?25h")
            sys.stdout.flush()
            rc = subprocess.call(argv,
                                 cwd=(cwd or os.path.dirname(targets[0]) or None))
        except (OSError, ValueError) as exc:
            rc = -1
            print(f"\n启动失败: {exc}")
            time.sleep(1.2)
        finally:
            try:
                curses.reset_prog_mode()
                curses.mousemask(curses.ALL_MOUSE_EVENTS)
                sys.stdout.write("\x1b[?1006h")
                sys.stdout.flush()
                curses.curs_set(0)
            except curses.error:
                pass
            stdscr.erase()
            stdscr.refresh()
            mode = MODE_LIST
            dirty = True
            if len(targets) == 1:
                set_status(f"已用「{prog_name}」打开 "
                           f"{os.path.basename(targets[0])}（退出码 {rc}）")
            else:
                set_status(f"已用「{prog_name}」批量打开 "
                           f"{len(targets)} 项（退出码 {rc}）")

    def assoc_apply_current():
        """把当前光标这一项的程序，设成目标后缀类型的默认关联"""
        nonlocal dirty
        if not ow_items:
            return
        idx = max(0, min(len(ow_items) - 1, ow_sel))
        item = ow_items[idx]
        prefix = item[1]
        flag = item[2] if len(item) > 2 else True
        if not prefix or flag in ("browse", "browse_bin"):
            set_status("这一项没有具体程序；先选一个真程序再按 A")
            return
        ext = assoc_ext_of(ow_path)
        if not ext:
            set_status("这个目标没有扩展名，没法按类型关联（可以记在 :assoc 里）")
            return
        name = os.path.basename(prefix[0])
        keep = [str(x) for x in prefix]
        if keep and keep[-1] == ow_path:      # 存"只带参数"的模板，目标运行时再拼
            keep = keep[:-1]
        d = assoc_load()
        d[ext] = {"argv": keep,
                  "wait": bool(flag),
                  "label": item[0]}
        err = assoc_save(d)
        if err:
            set_status(f"写入关联失败: {err}")
        else:
            set_status(f"已把 {ext} 关联到「{name}」，下次 Alt+R 里置顶（配置 {ASSOC_PATH}）")
            open_openwith()      # 立刻重排，让★跑到第一行
        dirty = True

    def run_open_with(idx=None):
        nonlocal mode, dirty
        if idx is None:
            idx = ow_sel
        if not ow_items or idx < 0 or idx >= len(ow_items):
            return
        item = ow_items[idx]
        prefix = item[1]
        flag = item[2] if len(item) > 2 else True
        if flag == "browse":
            open_prog_search()
            return
        if flag == "browse_bin":
            open_app_browse()
            return
        if not prefix:
            set_status("这一项没有可用程序")
            return
        set_status(f"正在用「{os.path.basename(prefix[0])}」打开 "
                   f"{len(ow_targets or [ow_path])} 项…")
        dirty = True
        launch_program(prefix, bool(flag))

    def run_searched_program():
        nonlocal mode, dirty
        progs = filtered_programs()
        if not progs:
            set_status("没有匹配的程序")
            return
        idx = max(0, min(len(progs) - 1, ow_prog_sel))
        path = progs[idx][1]
        set_status(f"正在用「{os.path.basename(path)}」打开…")
        dirty = True
        # 搜索出来的程序一律按"终端程序"处理（等它退出后回列表）
        launch_program([path], True)

    def open_props():
        nonlocal prop_text, prop_title, prop_path, prop_off, prop_msg, mode, dirty
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        paths = [e["path"] for e in ents]
        prop_text = props_lines(paths)
        prop_title = (os.path.basename(paths[0].rstrip("/")) if len(paths) == 1
                      else f"{len(paths)} 项选中")
        prop_path = paths[0] if len(paths) == 1 else ""
        prop_off = 0
        prop_msg = ""
        mode = MODE_PROPS
        dirty = True

    # ---------------- F2 重命名 / Ctrl+N 新建文件夹 / Shift+Delete 彻底删除 ----------------
    def open_quick_rename():
        """F2：只重命名光标所在的那一项（不是整批选中项）"""
        nonlocal rename_target, rename_buf, rename_cur, rename_note, mode, dirty
        if not scan_entries:
            set_status("当前目录为空")
            return
        e = scan_entries[min(cursor_idx, len(scan_entries) - 1)]
        if e.get("is_parent_link"):
            set_status("光标停在 “..” 上：先移到要改名的项目")
            return
        rename_target = e["path"]
        rename_buf = ""          # 替换语义：留空回车 = 不改（避免预填后追加）
        rename_cur = 0
        rename_note = ""
        mode = MODE_RENAME
        dirty = True

    def apply_quick_rename():
        nonlocal mode, rename_note, dirty
        raw = rename_buf.strip()
        old_base = os.path.basename(rename_target.rstrip("/"))
        if not raw:
            mode = MODE_LIST
            set_status(f"未改名：{old_base}")
            dirty = True
            return
        if raw in (".", "..") or "/" in raw:
            rename_note = "名字里不能有 /，也不能是 . 或 .."
            dirty = True
            return
        newp = os.path.join(os.path.dirname(rename_target.rstrip("/")) or "/", raw)
        if newp == rename_target:
            rename_note = "和原名一样"
            dirty = True
            return
        if os.path.exists(newp):
            rename_note = f"已存在同名：{raw}"
            dirty = True
            return
        try:
            os.rename(rename_target, newp)
        except OSError as e:
            rename_note = f"重命名失败：{getattr(e, 'strerror', None) or e}"
            dirty = True
            return
        mode = MODE_LIST
        rescan_directory()
        set_status(f"✓ 已重命名：{old_base} → {raw}")
        dirty = True

    def _host_unique(base, ext=""):
        cand = base + ext
        i = 2
        while os.path.exists(os.path.join(current_pwd, cand)):
            cand = f"{base} ({i}){ext}"
            i += 1
        return cand

    def _host_select(path):
        nonlocal cursor_idx
        for i, e in enumerate(scan_entries):
            if e["path"] == path:
                cursor_idx = i
                break

    def host_new_text():
        nonlocal dirty
        name = _host_unique("新建文本文档", ".txt")
        p = os.path.join(current_pwd, name)
        try:
            with open(p, "xb"):
                pass
        except OSError as e:
            set_status(f"新建失败：{getattr(e, 'strerror', None) or e}")
            return
        rescan_directory()
        _host_select(p)
        set_status(f"已新建 {name}，现在进编辑器（保存退出就回来）")
        launch_editor_path(p)
        rescan_directory()
        _host_select(p)
        dirty = True

    def host_new_briefcase():
        nonlocal dirty
        name = _host_unique("新建公文包")
        d = os.path.join(current_pwd, name)
        try:
            os.makedirs(d)
        except OSError as e:
            set_status(f"建公文包失败：{getattr(e, 'strerror', None) or e}")
            return
        try:
            with open(os.path.join(d, "desktop.ini"), "wb") as f:
                f.write(briefcase_desktop_ini())
            with open(os.path.join(d, "Briefcase Database"), "wb") as f:
                f.write(briefcase_db())
        except OSError as e:
            set_status(f"写公文包文件失败：{getattr(e, 'strerror', None) or e}")
            return
        rescan_directory()
        _host_select(d.rstrip("/"))
        set_status(f"已新建公文包 {name}（desktop.ini CLSID + Briefcase Database）")
        dirty = True

    def host_new_vcf():
        nonlocal dirty
        name = _host_unique("新建联系人", ".vcf")
        p = os.path.join(current_pwd, name)
        try:
            with open(p, "wb") as f:
                f.write(vcard_text())
        except OSError as e:
            set_status(f"新建名片失败：{getattr(e, 'strerror', None) or e}")
            return
        rescan_directory()
        _host_select(p)
        set_status(f"已新建 {name}，现在进编辑器：填 FN / TEL / EMAIL 后保存")
        launch_editor_path(p)
        rescan_directory()
        _host_select(p)
        dirty = True

    def open_new_folder():
        nonlocal mkdir_buf, mkdir_cur, mkdir_note, mode, dirty
        mkdir_buf = ""
        mkdir_cur = 0
        mkdir_note = ""
        mode = MODE_MKDIR
        dirty = True

    def apply_new_folder():
        nonlocal mode, mkdir_note, dirty, cursor_idx
        raw = mkdir_buf.strip()
        if not raw:
            mode = MODE_LIST
            set_status("未新建")
            dirty = True
            return
        if raw.startswith("/") or raw in (".", ".."):
            mkdir_note = "名字不能以 / 开头，也不能是 . 或 .."
            dirty = True
            return
        p = os.path.join(current_pwd, raw)
        if os.path.exists(p):
            mkdir_note = f"已存在同名：{raw}"
            dirty = True
            return
        try:
            os.makedirs(p)        # 允许 a/b 一次建多级
        except OSError as e:
            mkdir_note = f"创建失败：{getattr(e, 'strerror', None) or e}"
            dirty = True
            return
        mode = MODE_LIST
        rescan_directory()
        for i, e in enumerate(scan_entries):
            if e["path"] == p:
                cursor_idx = i
                break
        set_status(f"✓ 已新建文件夹：{raw}")
        dirty = True

    def delete_from_selection():
        """Shift+Delete：不覆写内容，直接移除（仍走两级确认）"""
        nonlocal all_selected_entries, delete_mode, mode, dirty
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        all_selected_entries = ents
        delete_mode = "unlink"
        mode = MODE_CONFIRM1
        dirty = True

    def do_permanent_delete():
        """踩着两级确认后的真删除：目录用 rmtree，文件用 remove，不覆写"""
        nonlocal mode, delete_mode
        ok = 0
        fail = 0
        first_err = ""
        for ent in all_selected_entries:
            if ent.get("is_parent_link"):
                continue
            p = ent["path"]
            if not os.path.exists(p):
                continue
            try:
                if os.path.isdir(p):
                    shutil.rmtree(p)
                else:
                    os.remove(p)
                ok += 1
            except OSError as e:
                fail += 1
                if not first_err:
                    first_err = f"{os.path.basename(p.rstrip('/'))}: " \
                                f"{getattr(e, 'strerror', None) or e}"
        delete_mode = "shred"
        mode = MODE_LIST
        rescan_directory()
        msg = f"✓ 已彻底删除 {ok} 项（未覆写内容）"
        if fail:
            msg += f"，✗ {fail} 项失败（{first_err}）"
        set_status(msg)

    # ---------------- Root：磁盘检测（坏块/坏扇区） ----------------
    DK_TREE = {"磁盘": {
        "磁盘检测（坏块/坏扇区）": [],
        "分区设备管理": ["创建分区…", "删除分区…", "重命名卷…", "设置分区大小…",
                        "设置MBR…", "刷新MBR", "切换分区表类型（MBR/GPT）…"],
        "清除扇区数据（格式化扇区）": ["整盘 · 填 0…", "整盘 · 随机数据…"],
        "擦除空闲空间（格式化空闲区）": ["未分配扇区 · 填 0…", "未分配扇区 · 随机数据…"],
    }}
    PART_ITEMS = DK_TREE["磁盘"]["分区设备管理"]
    DK_TREE["磁盘数据"] = {
        "磁盘复制到…": ["镜像文件…", "磁盘设备…"],
        "分区复制到…": ["镜像文件…", "目标分区…", "目标磁盘的目标分区…"],
        "从镜像/磁盘设备复制到…": ["目标磁盘设备…", "目标磁盘设备的目标分区…",
                                   "目标镜像文件…"],
        "备份磁盘为虚拟磁盘…": ["VMDK（描述符 + -flat.vmdk）…", "VHD（固定大小）…"],
        "创建虚拟机磁盘…": ["VMDK（monolithicFlat）…", "VHD（固定大小）…", "RAW / IMG…"],
    }
    XC_TREE = DK_TREE["磁盘数据"]
    # 柱面格状态：0 未检测 / 1 优秀 / 2 良好 / 3 正常 / 4 一般 / 5 欠佳 / 6 严重 / 7 损坏 / 8 已修复
    DK_GRADES = ("未检测", "优秀", "良好", "正常", "一般", "欠佳",
                 "严重", "损坏", "已修复")
    DK_MS_STEPS = ((12, 1), (25, 2), (50, 3), (100, 4), (250, 5))

    def dk_grade(ms_per_mib):
        """每 MiB 读取耗时(ms) → 档位；超过 250ms 记“严重”，读不出才是“损坏”"""
        for lim, g in DK_MS_STEPS:
            if ms_per_mib <= lim:
                return g
        return 6

    def dk_set_range(arg):
        """`:range 100-2000` 只扫这一段柱面；`:range all` 恢复全盘"""
        dk = DK
        a = (arg or "").strip().lower()
        if not a or a in ("all", "full", "全盘", "all-disk"):
            dk["cyl0"] = dk["cyl1"] = None
            dk["msg"] = "检测范围: 全盘"
            return
        nc = dk["ncells"] or 0
        try:
            if "-" in a:
                p1, p2 = a.split("-", 1)
                c0 = int(p1) if p1.strip() else 0
                c1 = int(p2) if p2.strip() else nc - 1
            else:
                c0 = c1 = int(a)
        except ValueError:
            dk["msg"] = "用法: :range 100-2000（柱面格号）或 :range all"
            return
        if nc:
            c0 = max(0, min(nc - 1, c0))
            c1 = max(0, min(nc - 1, c1))
        else:
            c0, c1 = max(0, c0), max(0, c1)
        if c1 < c0:
            c0, c1 = c1, c0
        dk["cyl0"], dk["cyl1"] = c0, c1
        dk["msg"] = f"检测范围: 柱面 {c0}-{c1}（共 {c1 - c0 + 1} 格）"

    def dk_map_cols(w):
        return max(10, w - 24)

    def dk_dev_path(name):
        for base in ("/dev/block", "/dev"):
            p2 = os.path.join(base, name)
            if os.path.exists(p2):
                return p2
        return os.path.join("/dev/block", name)

    def dk_size_of(name):
        for base in ("/sys/block", "/sys/class/block"):
            f = os.path.join(base, name, "size")
            try:
                with open(f, "r") as fh:
                    return int(fh.read().strip() or 0) * 512
            except (OSError, ValueError):
                continue
        return 0

    def dk_scan_disks():
        """列出块设备（跳过 loop/ram/zram 这些内存假设备）+ 分区"""
        dk = DK
        names = []
        try:
            for nm in sorted(os.listdir("/sys/block")):
                if nm.startswith(("loop", "ram", "zram", "dm-")):
                    continue
                names.append(nm)
        except OSError:
            names = []
        # /proc/partitions 兜底（容器里 /sys 可能不全）
        if not names:
            try:
                with open("/proc/partitions", "r") as fh:
                    for line in fh.readlines()[2:]:
                        parts = line.split()
                        if len(parts) >= 4:
                            n2 = parts[3]
                            if re.match(r"^(sd|mmcblk|nvme|vd|xvd)", n2) \
                                    and re.match(r"^(sd[a-z]+|mmcblk\d+|nvme\d+n\d+|vd[a-z]+|xvd[a-z]+)$", n2):
                                names.append(n2)
            except OSError:
                pass
        dk["disks"] = [(nm, dk_dev_path(nm), dk_size_of(nm)) for nm in names]
        # 诊断开关：FILESHREDDER_DEV=/path/to/file 时把它当一个"磁盘"来测（不碰真实设备）
        _dev = os.environ.get("FILESHREDDER_DEV", "").strip()
        for k, one in enumerate([x for x in _dev.split(os.pathsep) if x.strip()]):
            one = one.strip()
            if os.path.exists(one):
                dk["disks"].insert(k, (f"(诊断文件{k + 1})", one, os.path.getsize(one)))
        dk["disk_idx"] = 0
        dk_scan_parts()

    def dk_scan_parts():
        dk = DK
        if not dk["disks"]:
            dk["parts"] = []
            dk["part_idx"] = 0
            return
        nm = dk["disks"][dk["disk_idx"]][0]
        parts = []
        try:
            for sub in sorted(os.listdir(os.path.join("/sys/block", nm))):
                if sub == nm or not sub.startswith(nm[:12]):
                    continue
                if not os.path.isdir(os.path.join("/sys/block", nm, sub)):
                    continue
                if not re.match(r"^(mmcblk\d+p\d+|sd[a-z]+\d+|nvme\d+n\d+p\d+|vd[a-z]+\d+|xvd[a-z]+\d+)$", sub):
                    continue
                parts.append((sub, dk_dev_path(sub), dk_size_of(sub)))
        except OSError:
            pass
        if not parts:
            # 没有子分区就直接用整盘
            parts = [(nm, dk["disks"][dk["disk_idx"]][1], dk["disks"][dk["disk_idx"]][2])]
        dk["parts"] = parts
        dk["part_idx"] = 0

    def dk_cur_dev():
        dk = DK
        if not dk["parts"]:
            return "", 0
        nm, path, size = dk["parts"][min(dk["part_idx"], len(dk["parts"]) - 1)]
        return path, size

    def dk_fmt_size(n):
        for unit in ("B", "KB", "MB", "GB", "TB"):
            if n < 1024 or unit == "TB":
                return f"{n:.1f} {unit}" if unit != "B" else f"{int(n)} B"
            n /= 1024.0

    def dk_eta(dk):
        if dk["state"] != "running" or dk["speed"] <= 0:
            return ""
        left = max(0, dk["total"] - dk["off"])
        sec = left / dk["speed"]
        if sec < 60:
            return f"剩余 {int(sec)}s"
        if sec < 3600:
            return f"剩余 {int(sec // 60)}m{int(sec % 60):02d}s"
        return f"剩余 {int(sec // 3600)}h{int(sec % 3600 // 60):02d}m"

    def dk_start_scan():
        """ENTER：开始顺序读扫描。读失败=EIO 即记为坏块/坏扇区"""
        dk = DK
        if dk["state"] == "running":
            dk["msg"] = "正在扫描中（ESC 先停止）"
            return
        path, size = dk_cur_dev()
        if not path or not size:
            dk["msg"] = "没有可用的分区（先按 D 选磁盘）"
            return
        try:
            fh = open(path, "rb")
        except PermissionError:
            dk["state"] = "error"
            dk["msg"] = (f"读取被拒绝: {path} —— 需要 root。"
                         "Termux 里用 su 启动（su -c 'fileshredder'）")
            return
        except OSError as e:
            dk["state"] = "error"
            dk["msg"] = f"打不开 {path}：{getattr(e, 'strerror', None) or e}"
            return
        ncells = max(1, dk["ncells"] or 64)
        dk["cells"] = [0] * ncells
        dk["ncells"] = ncells
        span = max(1, size // ncells)
        dk["span"] = span
        # 检测范围：默认全盘；:range a-b 只扫 [a,b] 这一段柱面
        c0 = 0 if dk["cyl0"] is None else max(0, min(ncells - 1, dk["cyl0"]))
        c1 = (ncells - 1 if dk["cyl1"] is None
              else max(0, min(ncells - 1, dk["cyl1"])))
        if c1 < c0:
            c0, c1 = c1, c0
        r_start = c0 * span
        r_end = min(size, (c1 + 1) * span) if c1 < ncells - 1 else size
        dk["rng_start"] = r_start
        dk["total"] = r_end
        dk["off"] = r_start
        dk["bad"] = 0
        dk["ok"] = 0
        dk["bad_offsets"] = []
        dk["sel_cell"] = 0
        dk["state"] = "running"
        dk["stop"] = False
        dk["t0"] = time.time()
        dk["elapsed"] = 0.0
        dk["speed"] = 0.0
        dk["msg"] = ""
        block = dk["block"]

        def worker():
            f = fh
            off = r_start
            t0 = time.time()
            last_t = t0
            last_off = 0
            try:
                while off < r_end:
                    if dk["stop"]:
                        break
                    try:
                        f.seek(off)
                        _t_read = time.time()
                        data = f.read(block)
                        dt_ms = (time.time() - _t_read) * 1000.0
                    except OSError:
                        # 读失败（EIO）= 坏块/坏扇区：记一笔，跳过这一块继续往后扫
                        cell = min(ncells - 1, off // dk["span"])
                        bend = min(size, off + block)
                        c_end = min(ncells - 1, (bend - 1) // dk["span"])
                        for c in range(cell, c_end + 1):
                            dk["cells"][c] = 7          # 损坏：读都读不出来
                        dk["bad"] += 1
                        dk["bad_offsets"].append((cell, off))
                        off = bend
                        dk["off"] = off
                        continue
                    if not data:
                        break
                    n = len(data)
                    end = off + n
                    c0 = min(ncells - 1, off // dk["span"])
                    c1 = min(ncells - 1, (end - 1) // dk["span"])
                    # 按“每 MiB 耗时”归到 DG 的 7 档（越慢档位越低）
                    g = dk_grade(dt_ms * 1048576.0 / max(1, n))
                    for c in range(c0, c1 + 1):
                        v = dk["cells"][c]
                        if v == 0 or (v != 8 and g > v):
                            dk["cells"][c] = g
                    dk["ok"] += n
                    off = end
                    dk["off"] = off
                    now = time.time()
                    if now - last_t >= 0.5:
                        dk["speed"] = (off - last_off) / max(1e-6, now - last_t)
                        dk["elapsed"] = now - t0
                        last_t = now
                        last_off = off
            finally:
                try:
                    f.close()
                except OSError:
                    pass
                dk["elapsed"] = time.time() - dk["t0"]
                dk["state"] = "stopped" if dk["stop"] else "done"

        th = threading.Thread(target=worker, daemon=True)
        th.start()
        dk["thread"] = th

    def dk_repair_cell():
        """Ctrl+Enter / R：对选中柱面里记录到的坏块写零，尝试让 EMMC 重映射"""
        dk = DK
        cell = dk["sel_cell"]
        offs = [o for (c, o) in dk["bad_offsets"] if c == cell]
        if not offs:
            dk["msg"] = "这个柱面没有记录到坏块（先跑一遍扫描）"
            return
        path, _size = dk_cur_dev()
        try:
            fh = open(path, "r+b")
        except PermissionError:
            dk["msg"] = "写入被拒绝：修复需要 root（su -c 'fileshredder'）"
            return
        except OSError as e:
            dk["msg"] = f"打不开 {path}：{getattr(e, 'strerror', None) or e}"
            return
        n_ok = n_fail = 0
        try:
            for o in offs:
                try:
                    fh.seek(o)
                    fh.write(b"\x00" * min(dk["block"], 4096))
                    fh.flush()
                    os.fsync(fh.fileno())
                    n_ok += 1
                except OSError:
                    n_fail += 1
        finally:
            try:
                fh.close()
            except OSError:
                pass
        if n_ok:
            nc2 = len(dk["cells"])
            span = dk["span"] or 1
            for (c, o) in [(c, o) for (c, o) in dk["bad_offsets"] if c == cell]:
                c1 = min(nc2 - 1, (o + dk["block"] - 1) // span)
                for cc in range(c, c1 + 1):
                    dk["cells"][cc] = 8        # 已修复
            dk["bad"] = max(0, dk["bad"] - n_ok)
            dk["bad_offsets"] = [(c, o) for (c, o) in dk["bad_offsets"] if c != cell]
        dk["msg"] = (f"修复: 写入成功 {n_ok} 个块" +
                     (f"，失败 {n_fail} 个" if n_fail else "") +
                     "（原数据已丢失；坏块是否能被控制器重映射取决于硬件）")

    # ---------------- Root：分区设备管理 ----------------
    MBR_TYPES = {0x83: "Linux", 0x0B: "FAT32", 0x0C: "FAT32 LBA", 0x07: "NTFS/exFAT",
                 0x05: "扩展", 0x0F: "扩展 LBA", 0xEE: "GPT 保护", 0x82: "Linux swap",
                 0x06: "FAT16", 0x04: "FAT16", 0x01: "FAT12", 0xA5: "FreeBSD"}
    PM = {"sel": 0, "msg": "", "confirm": None, "pre": ""}
    PF = {"title": "", "fields": [], "sel": 0, "note": "", "cb": None}
    PX = {"desc": "", "cmds": [], "out": [], "state": "confirm", "warn": "",
          "soft": False, "back": ""}

    def pt_read(path):
        """纯 Python 解析分区表（不依赖 parted）：返回 (label, [分区字典])"""
        try:
            with open(path, "rb") as f:
                head = f.read(512)
                if len(head) < 512:
                    return ("none", [])
                if head[510:512] != b"\x55\xaa":
                    return ("none", [])
                if any(head[446 + i * 16 + 4] == 0xEE for i in range(4)):
                    f.seek(512)
                    hdr = f.read(92)
                    if len(hdr) < 92:
                        return ("gpt", [])
                    ent_lba = int.from_bytes(hdr[72:80], "little")
                    num = min(128, int.from_bytes(hdr[80:84], "little") or 0)
                    esz = int.from_bytes(hdr[84:88], "little") or 128
                    f.seek(ent_lba * 512)
                    parts = []
                    for i in range(num):
                        e = f.read(esz)
                        if not e or len(e) < 56:
                            break
                        if e[0:16] == b"\x00" * 16:
                            continue
                        parts.append({"num": i + 1,
                                      "lba0": int.from_bytes(e[32:40], "little"),
                                      "lba1": int.from_bytes(e[40:48], "little"),
                                      "type": "GPT", "tag": ""})
                    return ("gpt", parts)
                parts = []
                for i in range(4):
                    e = head[446 + i * 16:446 + (i + 1) * 16]
                    typ = e[4]
                    lba0 = int.from_bytes(e[8:12], "little")
                    cnt = int.from_bytes(e[12:16], "little")
                    if typ == 0 or cnt == 0:
                        continue
                    parts.append({"num": i + 1, "lba0": lba0, "lba1": lba0 + cnt - 1,
                                  "type": MBR_TYPES.get(typ, f"0x{typ:02X}"),
                                  "tag": ""})
                return ("msdos", parts)
        except (OSError, ValueError, IndexError) as e:
            return ("error", [{"num": 0, "lba0": 0, "lba1": 0,
                               "type": f"读取失败: {e}"[:16], "tag": ""}])

    def pt_refresh():
        dk = DK
        path, size = dk_cur_dev()
        if not path:
            dk["pt_label"], dk["pt_parts"] = "", []
            return
        lab, parts = pt_read(path)
        dk["pt_label"], dk["pt_parts"] = lab, parts

    def pt_dev_size(path):
        try:
            return os.path.getsize(path)
        except OSError:
            return 0

    def pt_parts_on_disk():
        """磁盘名 → /dev/block 下面按名字拼出来的分区（读不到就退回 sysfs）"""
        dk = DK
        if not dk["disks"]:
            return []
        nm, path, _sz = dk["disks"][min(dk["disk_idx"], len(dk["disks"]) - 1)]
        out = []
        for (_n2, p2, _s2) in dk["parts"]:
            out.append(p2)
        return out

    def pt_guard(path, destructive=True):
        """返回错误串；None = 放行"""
        dk = DK
        if not path:
            return "没有可用的磁盘（先按 D 选一个）"
        if not os.path.exists(path):
            return f"目标不存在: {path}"
        if os.path.isfile(path):
            return None                  # 诊断镜像文件，允许直接练手
        if not destructive:
            return None
        try:
            with open("/proc/mounts", "r", encoding="utf-8", errors="replace") as f:
                mounts = [ln.split()[0] for ln in f if ln.strip()]
        except OSError:
            mounts = []
        base = os.path.basename(path)
        for src in mounts:
            if src == path or src.startswith("/dev/" + base):
                return (f"磁盘上有分区正被挂载（{src}）：分区表一动就会毁数据，"
                        "先 umount 再操作")
        if os.geteuid() != 0:
            return "改分区表要 root：用 su 启动（su -c 'fileshredder'）"
        return None

    def pt_tool(names):
        for n in names:
            w = shutil.which(n)
            if w:
                return w
        return ""

    def px_begin(desc, cmds, warn="", soft=False, back=""):
        nonlocal mode, dirty
        PX["desc"], PX["cmds"], PX["warn"] = desc, [list(c) for c in cmds], warn
        PX["out"], PX["state"], PX["soft"] = [], "confirm", soft
        PX["back"] = back or MODE_PARTMNGR
        mode = MODE_PARTEXEC
        dirty = True

    def px_run():
        nonlocal dirty
        outs = []
        ok = True
        for c in PX["cmds"]:
            outs.append("$ " + " ".join(c))
            try:
                r = subprocess.run(c, capture_output=True, text=True, timeout=300)
            except (OSError, subprocess.SubprocessError) as e:
                outs.append(f"! 执行失败: {e}")
                ok = False
                break
            for ln in (r.stdout or "").strip().splitlines():
                outs.append("  " + ln)
            for ln in (r.stderr or "").strip().splitlines():
                # dd 之类把统计信息写 stderr，返回码 0 就别标成错误
                outs.append(("! " if r.returncode else "· ") + ln)
            if r.returncode != 0:
                if PX["soft"]:
                    outs.append("· 忽略（软操作）")
                    continue
                ok = False
                break
        PX["out"] = outs
        PX["state"] = "ok" if ok else "fail"
        dk_scan_disks()
        dk_scan_parts()
        pt_refresh()
        dirty = True

    def part_form_open(title, fields, cb):
        nonlocal mode, dirty
        PF["title"] = title
        PF["fields"] = [{"k": k, "lab": lab, "val": str(v), "cur": len(str(v))}
                        for (k, lab, v) in fields]
        PF["sel"], PF["note"], PF["cb"] = 0, "", cb
        mode = MODE_PARTFORM
        dirty = True

    def part_cur_part():
        dk = DK
        parts = dk["pt_parts"]
        if not parts:
            return None
        return parts[min(max(0, PM["sel"]), len(parts) - 1)]

    def part_dev_of(p0):
        dk = DK
        if not dk["disks"]:
            return ""
        nm = dk["disks"][min(dk["disk_idx"], len(dk["disks"]) - 1)][0]
        path = dk["disks"][min(dk["disk_idx"], len(dk["disks"]) - 1)][1]
        if os.path.isfile(path):
            return f"{path}p{p0['num']}"
        return path + f"p{p0['num']}" if nm.startswith(("mmcblk", "loop", "nbd",
                                                      "pmem")) else path + str(p0["num"])

    def _mkpart_cb(f):
        path, _sz = dk_cur_dev()
        if not shutil.which("parted"):
            raise ValueError("没装 parted：pkg install parted（Termux 的 root-repo），"
                             "或在 proot 里用 Debian 的 parted")
        try:
            a, b = float(f["start"]), float(f["end"])
        except ValueError:
            raise ValueError("起止都写数字，单位 MB")
        if b <= a or a < 0:
            raise ValueError("结束必须大于起始（单位 MB）")
        fs = f["fs"].strip().lower() or "不格式化"
        fsarg = {"不格式化": "ext2", "none": "ext2", "": "ext2"}.get(fs, fs)
        cmds = [["parted", "-s", path, "unit", "MB", "mkpart", "primary",
                 fsarg, f"{a:g}", f"{b:g}"]]
        return (f"创建分区（{a:g}-{b:g} MB）",
                cmds,
                "只写分区表，不格式化；建完记得 mkfs（例如 mkfs.ext4 "
                f"{path}pN）—— 格式化会覆盖该段数据", "")

    def part_dispatch(kind):
        nonlocal mode, dirty
        dk = DK
        path, _sz = dk_cur_dev()
        if kind == "refresh":
            err = pt_guard(path, destructive=False)
            if err:
                dk["pt_msg"] = err
                dirty = True
                return
            tool = pt_tool(("partprobe", "blockdev"))
            if not tool:
                dk["pt_msg"] = "没有 partprobe / blockdev：改完分区表可能要先重插卡才认"
                dirty = True
                return
            if os.path.basename(tool) == "partprobe":
                px_begin("刷新 MBR / 重读分区表", [[tool, path]],
                         "只是让内核重读分区表，不动数据")
            else:
                px_begin("刷新 MBR / 重读分区表", [[tool, "--rereadpt", path]],
                         "只是让内核重读分区表，不动数据")
            return
        err = pt_guard(path)
        if err:
            dk["pt_msg"] = err
            dirty = True
            return
        if kind == "create":
            part_form_open("创建分区 · 输入范围（单位 MB）",
                           [("start", "起始 MB", "0"), ("end", "结束 MB", "1024"),
                            ("fs", "文件系统标记(可空)", "")], _mkpart_cb)
        elif kind in ("delete", "rename", "resize"):
            p0 = part_cur_part()
            if not p0:
                dk["pt_msg"] = "没有选中分区（这个磁盘还没有分区）"
                dirty = True
                return
            n = p0["num"]
            if kind == "delete":
                if not shutil.which("parted"):
                    dk["pt_msg"] = "没装 parted：pkg install parted"
                    dirty = True
                    return
                px_begin(f"删除分区 #{n}",
                         [["parted", "-s", path, "rm", str(n)]],
                         "删掉分区表项=那一段数据失去归属，等于丢数据；先备份", "")
            elif kind == "rename":
                part_form_open(f"重命名卷 · 分区 #{n}",
                               [("name", "卷标（≤11 字符 / GPT 可长）",
                                 p0.get("tag", "") or "")], _rename_cb)
            else:
                mb = max(0, p0["lba1"]) * 512 / (1024 * 1024)
                part_form_open(f"设置分区大小 · 分区 #{n}",
                               [("end", "新结束位置 MB", f"{mb:.0f}")], _resize_cb)
        elif kind == "mbr":
            part_form_open("设置 MBR · 写主引导记录（前 440 字节）",
                           [("src", "来源(mbr.bin 路径 / zero)", "auto")], _mbr_cb)
        elif kind == "label":
            part_form_open("切换分区表类型",
                           [("lab", "目标类型(msdos / gpt)",
                             "gpt" if dk["pt_label"] == "msdos" else "msdos")],
                           _label_cb)

    def _rename_cb(f):
        p0 = part_cur_part()
        nm = f["name"].strip()
        if not nm:
            raise ValueError("卷标不能为空")
        path, _sz = dk_cur_dev()
        cmds = []
        if DK["pt_label"] == "gpt" and shutil.which("parted"):
            cmds.append(["parted", "-s", path, "name", str(p0["num"]), nm])
        dev = part_dev_of(p0)
        if shutil.which("e2label"):
            cmds.append(["e2label", dev, nm])
        if shutil.which("fatlabel"):
            cmds.append(["fatlabel", dev, nm])
        if not cmds:
            raise ValueError("没有 parted/e2label/fatlabel 可以改名")
        return (f"重命名卷 #{p0['num']} → {nm}", cmds,
                "只改卷标，不动数据（GPT 名字写在分区表里，ext/fat 卷标写文件系统里）",
                "soft")

    def _resize_cb(f):
        p0 = part_cur_part()
        try:
            e = float(f["end"])
        except ValueError:
            raise ValueError("结束位置写数字（单位 MB）")
        path, _sz = dk_cur_dev()
        if not shutil.which("parted"):
            raise ValueError("没装 parted：pkg install parted")
        return (f"设置分区 #{p0['num']} 大小 → 结束于 {e:g} MB",
                [["parted", "-s", path, "unit", "MB", "resizepart",
                  str(p0["num"]), f"{e:g}"]],
                "只改分区表边界，文件系统之后还要 resize2fs / resize.f2fs 才能用满",
                "")

    def _mbr_cb(f):
        src = f["src"].strip().lower() or "auto"
        path, _sz = dk_cur_dev()
        if src == "auto":
            for c in ("/usr/share/syslinux/mbr.bin",
                      os.path.join(os.environ.get("PREFIX", "/usr"), "share",
                                   "syslinux", "mbr.bin")):
                if os.path.exists(c):
                    src = c
                    break
        if src == "auto":
            raise ValueError("没找到 mbr.bin；可以把来源填 zero（清空前 440 字节），"
                             "或给一个 mbr.bin 的路径")
        if src == "zero":
            cmds = [["dd", "if=/dev/zero", f"of={path}", "bs=440", "count=1",
                     "conv=notrunc"]]
            return ("清零主引导记录（前 440 字节）", cmds,
                    "清掉 MBR 引导码后这张盘不能直接启动，但分区表（446 起）保留", "")
        if not os.path.exists(src):
            raise ValueError(f"找不到 {src}")
        return ("写入主引导记录", [["dd", f"if={src}", f"of={path}", "bs=440",
                                    "count=1", "conv=notrunc"]],
                "只覆盖前 440 字节引导码，分区表在 446 之后不受影响", "")

    def _label_cb(f):
        want = f["lab"].strip().lower()
        if want not in ("msdos", "gpt"):
            raise ValueError("目标只能写 msdos 或 gpt")
        path, _sz = dk_cur_dev()
        if not shutil.which("parted"):
            raise ValueError("没装 parted：pkg install parted")
        return (f"切换分区表类型 → {want}",
                [["parted", "-s", path, "mklabel", want]],
                "mklabel 会重建整张分区表：原有分区项全部消失（数据还在盘上但没人指路），"
                "这条最狠，务必先备份", "")

    # ---------- 清除扇区数据 / 擦除空闲空间（DiskGenius「清除扇区数据」「清除空闲空间」）----------
    SW = {"path": "", "size": 0, "kind": "all", "fill": "zero", "ranges": [],
          "total": 0, "done": 0, "state": "idle", "msg": "", "note": "",
          "speed": 0.0, "t0": 0.0, "stop": False, "confirm": False,
          "passes": 1, "title": "",
          "start_s": 0, "end_s": 0, "edit": 0, "editing": False}

    def sw_free_ranges(path, size):
        """整盘里「不属于任何分区」的扇区区间（MBR/GPT 都按 LBA 算）"""
        ds = max(1, size // 512)
        label, parts = pt_read(path)
        used = []
        for p in parts:
            s0 = p.get("lba0")
            s1 = p.get("lba1")
            if s0 is None or s1 is None:
                continue
            s0 = max(0, min(ds - 1, int(s0)))
            s1 = max(0, min(ds - 1, int(s1)))
            if s1 < s0:
                s0, s1 = s1, s0
            used.append((s0, s1))
        used.sort()
        gaps = []
        cur = min(ds, 2048)          # 前 1 MiB 留给 MBR/GPT 主表，不动
        for s0, s1 in used:
            if s0 > cur:
                gaps.append((cur, s0 - 1))
            cur = max(cur, s1 + 1)
        if cur < ds:
            gaps.append((cur, ds - 1))
        # 末尾留 GPT 备份表的 33 扇区，别把自己后来的分区表擦坏
        if gaps and gaps[-1][1] >= ds - 34 and gaps[-1][0] <= ds - 34:
            gaps[-1] = (gaps[-1][0], ds - 34)
            if gaps[-1][1] < gaps[-1][0]:
                gaps.pop()
        return label, len(parts), gaps

    def sw_apply_custom(msg=""):
        """把 起始/结束 扇区落成 ranges；越界或倒挂就报错不动手"""
        sw = SW
        ds = max(1, sw["size"] // 512)
        try:
            s0 = int(str(sw["start_s"]).strip() or 0)
            s1 = int(str(sw["end_s"]).strip() or 0)
        except (TypeError, ValueError):
            sw["msg"] = "起始/结束必须是整数扇区号"
            return False
        s0 = max(0, min(ds - 1, s0))
        s1 = max(0, min(ds - 1, s1))
        if s1 < s0:
            s0, s1 = s1, s0
        sw["start_s"], sw["end_s"] = str(s0), str(s1)
        sw["kind"] = "custom"
        sw["ranges"] = [(s0, s1)]
        sw["total"] = (s1 - s0 + 1) * 512
        sw["done"] = 0
        sw["state"] = "idle"
        sw["confirm"] = False
        sw["title"] = "清除扇区数据（格式化扇区）"
        sw["note"] = (f"自定义 {s0} … {s1} 扇区（{s1 - s0 + 1} 个 / "
                      f"{dk_fmt_size(sw['total'])}）")
        sw["msg"] = msg or "范围已改为自定义扇区"
        return True

    def sw_open(kind, fill):
        """kind='all' 整盘 ｜ 'free' 未分配区；fill='zero' 填 0 ｜ 'random' 随机"""
        nonlocal mode, dirty
        if not DK["disks"]:
            dk_scan_disks()
        if not DK["disks"]:
            DK["msg"] = "没有找到磁盘/镜像"
            mode = MODE_ROOT
            dirty = True
            return
        idx = min(DK["disk_idx"], len(DK["disks"]) - 1)
        nm, path, size = DK["disks"][idx]
        SW["path"], SW["size"] = path, size
        SW["kind"], SW["fill"] = kind, fill
        SW["state"], SW["confirm"], SW["stop"] = "idle", False, False
        SW["done"], SW["t0"], SW["speed"], SW["msg"] = 0, 0.0, 0.0, ""
        SW["edit"], SW["editing"], SW["confirm"] = 0, False, False
        SW["start_s"], SW["end_s"] = 0, max(0, size // 512 - 1)
        SW["title"] = ("清除扇区数据（格式化扇区）" if kind == "all"
                       else "擦除空闲空间（格式化空闲区）")
        if kind == "all":
            SW["ranges"] = [(0, max(0, size // 512 - 1))]
            SW["note"] = f"整盘 {nm}：0 … {max(0, size // 512 - 1)} 扇区"
        else:
            label, nparts, gaps = sw_free_ranges(path, size)
            if not gaps:
                SW["ranges"] = []
                SW["note"] = f"分区表 {label}：没有未分配扇区（{nparts} 个分区占满整盘）"
                SW["msg"] = "没有可擦的空闲扇区"
            else:
                tot = sum(e - s0 + 1 for s0, e in gaps)
                SW["ranges"] = gaps
                SW["note"] = (f"分区表 {label}，{nparts} 个分区；未分配 {len(gaps)} 段 / "
                              f"{tot} 扇区（{dk_fmt_size(tot * 512)}）")
                # 输入框先填第一段的起止，改成自定义时有个合理起点
                SW["start_s"], SW["end_s"] = str(gaps[0][0]), str(gaps[-1][1])
        SW["total"] = sum(e - s0 + 1 for s0, e in SW["ranges"]) * 512
        mode = MODE_SECWIPE
        dirty = True

    def sw_eta():
        sw = SW
        if sw["state"] != "running" or sw["speed"] <= 0:
            return ""
        left = max(0, sw["total"] - sw["done"])
        sec = left / sw["speed"]
        if sec < 60:
            return f"{sec:.0f}s"
        if sec < 3600:
            return f"{sec / 60:.0f}m{int(sec % 60):02d}s"
        return f"{sec / 3600:.1f}h"

    def sw_start():
        sw = SW
        if sw["state"] == "running":
            sw["msg"] = "正在写入（ESC 先停）"
            return
        if not sw["ranges"] or sw["total"] <= 0:
            sw["msg"] = "没有可写的扇区范围"
            return
        path = sw["path"]
        try:
            fh = open(path, "r+b")
        except PermissionError:
            sw["state"] = "error"
            sw["msg"] = (f"写入被拒绝: {path} —— 需要 root。"
                         "Termux 里用 su 启动（su -c 'fileshredder'）")
            return
        except OSError as e:
            sw["state"] = "error"
            sw["msg"] = f"打不开 {path}：{getattr(e, 'strerror', None) or e}"
            return
        sw["state"] = "running"
        sw["stop"] = False
        sw["done"] = 0
        sw["t0"] = time.time()
        sw["speed"] = 0.0
        sw["msg"] = "正在写入…"
        fill = sw["fill"]
        chunk = 1 << 20

        def worker():
            t_last, d_last = time.time(), 0
            try:
                for s0, s1 in sw["ranges"]:
                    off = s0 * 512
                    end = (s1 + 1) * 512
                    while off < end:
                        if sw["stop"]:
                            raise _SwStop()
                        n = min(chunk, end - off)
                        data = b"\x00" * n if fill == "zero" else os.urandom(n)
                        fh.seek(off)
                        fh.write(data)
                        off += n
                        sw["done"] += n
                        now = time.time()
                        if now - t_last >= 0.25:
                            sw["speed"] = (sw["done"] - d_last) / (now - t_last)
                            t_last, d_last = now, sw["done"]
                fh.flush()
                sw["state"] = "done"
                sw["speed"] = (sw["done"] / max(0.001, time.time() - sw["t0"]))
                sw["msg"] = f"完成：已写入 {dk_fmt_size(sw['done'])}"
            except _SwStop:
                sw["state"] = "stopped"
                sw["msg"] = f"已停止（写入 {dk_fmt_size(sw['done'])}）"
            except OSError as e:
                sw["state"] = "error"
                sw["msg"] = f"写入失败: {getattr(e, 'strerror', None) or e}"
            except Exception as e:                      # 线程里别静默死掉
                sw["state"] = "error"
                sw["msg"] = f"内部错误: {e!r}"
            finally:
                try:
                    fh.close()
                except OSError:
                    pass

        th = threading.Thread(target=worker, daemon=True)
        th.start()

    # ---------- 磁盘数据：Ghost 式复制（磁盘/分区 ↔ 镜像） ----------
    XC = {"sub": "", "item": "", "src_kind": "disk", "dst_kind": "image",
          "src_disk": 0, "dst_disk": 0, "src_part": 0, "dst_part": 0,
          "src_img": "", "dst_img": "", "field": 0,
          "total": 0, "done": 0, "state": "idle", "msg": "", "confirm": False,
          "stop": False, "speed": 0.0, "t0": 0.0, "note": "", "title": ""}

    def xc_disk(i):
        if not DK["disks"]:
            dk_scan_disks()
        if not DK["disks"]:
            return None
        return DK["disks"][max(0, min(i, len(DK["disks"]) - 1))]

    def xc_parts(di):
        d = xc_disk(di)
        if not d:
            return [], 0
        _lbl, parts = pt_read(d[1])
        return parts, d[2]

    def xc_part_range(di, pi):
        parts, _dsz = xc_parts(di)
        if not parts:
            raise ValueError("这块盘上没有分区（先去 分区设备管理 建一个）")
        p = parts[max(0, min(pi, len(parts) - 1))]
        off = int(p["lba0"]) * 512
        ln = (int(p["lba1"]) - int(p["lba0"]) + 1) * 512
        return off, ln, f"分区{p['num']}"

    def xc_resolve(kind, di, pi, img):
        """-> (设备/文件路径, 起始字节, 长度, 人话标签)"""
        if kind == "disk":
            d = xc_disk(di)
            if not d:
                raise ValueError("没有可用磁盘")
            return d[1], 0, d[2], f"{d[0]} 整盘 {dk_fmt_size(d[2])}"
        if kind == "part":
            d = xc_disk(di)
            if not d:
                raise ValueError("没有可用磁盘")
            off, ln, tag = xc_part_range(di, pi)
            return d[1], off, ln, f"{d[0]} {tag} {dk_fmt_size(ln)}"
        if kind == "image":
            img = (img or "").strip()
            if not img:
                raise ValueError("镜像路径是空的（在该字段上直接敲路径）")
            if not os.path.exists(img):
                raise ValueError(f"镜像不存在: {img}")
            return img, 0, os.path.getsize(img), (f"镜像 {os.path.basename(img)} "
                                                  f"{dk_fmt_size(os.path.getsize(img))}")
        raise ValueError(f"未知来源类型 {kind}")

    def xc_default_img(name):
        return os.path.join(current_pwd, name)

    def xc_open(sub, item):
        nonlocal mode, dirty
        xc = XC
        xc.update({"sub": sub, "item": item, "state": "idle", "done": 0,
                   "total": 0, "msg": "", "confirm": False, "stop": False,
                   "speed": 0.0, "field": 0})
        xc["src_disk"] = xc["dst_disk"] = 0
        xc["src_part"] = xc["dst_part"] = 0
        if sub.startswith("备份磁盘为虚拟磁盘"):
            xc["src_kind"] = "disk"
            xc["dst_kind"] = "vmdk" if item.upper().startswith("VMDK") else "vhd"
            xc["dst_img"] = xc_default_img("disk.vmdk" if xc["dst_kind"] == "vmdk"
                                           else "disk.vhd")
        elif sub.startswith("磁盘复制"):
            xc["src_kind"] = "disk"
            xc["dst_kind"] = "image" if item.startswith("镜像") else "disk"
        elif sub.startswith("分区复制"):
            xc["src_kind"] = "part"
            xc["dst_kind"] = "image" if item.startswith("镜像") else "part"
        else:
            xc["src_kind"] = "image"
            xc["dst_kind"] = ("image" if item.startswith("目标镜像") else
                              "part" if "分区" in item else "disk")
        xc["src_img"] = xc_default_img("disk.img")
        if xc["dst_kind"] == "vmdk":
            xc["dst_img"] = xc_default_img("disk.vmdk")
        elif xc["dst_kind"] == "vhd":
            xc["dst_img"] = xc_default_img("disk.vhd")
        elif xc["dst_kind"] == "image":
            xc["dst_img"] = xc_default_img("disk.img" if xc["src_kind"] == "disk"
                                           else "part.img")
        else:
            xc["dst_img"] = ""
        xc["title"] = f"{sub[:-1] if sub.endswith('…') else sub} · {item[:-1] if item.endswith('…') else item}"
        # 目标磁盘默认挑另一块盘，别一上来就自己覆盖自己
        if xc["dst_kind"] in ("disk", "part") and len(DK["disks"]) > 1:
            xc["dst_disk"] = 1
        try:
            _p, _o, ln, _l = xc_resolve(xc["src_kind"], xc["src_disk"],
                                        xc["src_part"], xc["src_img"])
            xc["total"] = ln
        except ValueError:
            xc["total"] = 0
        xc["note"] = "D 换磁盘 | P 换分区 | S 换来源/目标类型 | TAB 切字段 | 镜像路径直接敲"
        mode = MODE_XCOPY
        dirty = True

    def xc_plan():
        """校验源与目标，返回 (src_path, s_off, s_len, dst_path, d_off, dst_len, 标签)"""
        xc = XC
        sp, so, s_len, s_lab = xc_resolve(xc["src_kind"], xc["src_disk"],
                                          xc["src_part"], xc["src_img"])
        if xc["dst_kind"] in ("image", "vmdk", "vhd"):
            dimg = (xc["dst_img"] or "").strip()
            if not dimg:
                raise ValueError("目标镜像路径是空的")
            if os.path.isdir(dimg):
                raise ValueError("目标镜像是个目录")
            dst_path, d_off, dst_len = dimg, 0, None
            if xc["dst_kind"] == "image":
                d_lab = f"镜像 {os.path.basename(dimg)}（新建/覆盖）"
            else:
                d_lab = (f"{xc['dst_kind'].upper()} {os.path.basename(dimg)}"
                         f"（新建/覆盖，源 {dk_fmt_size(s_len)}）")
        else:
            dst_path, d_off, dst_len, d_lab = xc_resolve(
                xc["dst_kind"], xc["dst_disk"], xc["dst_part"], "")
        if s_len <= 0:
            raise ValueError("源长度为 0")
        if dst_len is not None and dst_len < s_len:
            raise ValueError(f"目标装不下：源 {dk_fmt_size(s_len)} > 目标 {dk_fmt_size(dst_len)}")
        if (os.path.abspath(dst_path) == os.path.abspath(sp)
                and dst_len is not None and d_off == so):
            raise ValueError("源和目标指向同一处，会自己盖自己")
        return sp, so, s_len, dst_path, d_off, dst_len, s_lab, d_lab

    def xc_start():
        xc = XC
        if xc["state"] == "running":
            xc["msg"] = "正在复制（ESC 先停）"
            return
        try:
            sp, so, s_len, dp, doff, _dlen, s_lab, d_lab = xc_plan()
        except ValueError as e:
            xc["state"] = "error"
            xc["msg"] = str(e)
            return
        try:
            fsrc = open(sp, "rb")
        except PermissionError:
            xc["state"] = "error"
            xc["msg"] = f"读源被拒绝: {sp} —— 需要 root（su -c 'fileshredder'）"
            return
        except OSError as e:
            xc["state"] = "error"
            xc["msg"] = f"打不开源 {sp}：{getattr(e, 'strerror', None) or e}"
            return
        dkind = XC["dst_kind"]
        is_img = dkind in ("image", "vmdk", "vhd")
        if dkind == "vmdk":
            stem = dp[:-5] if dp.lower().endswith(".vmdk") else dp
            data_path = stem + "-flat.vmdk"
            desc_path = stem + ".vmdk"
        else:
            data_path, desc_path = dp, ""
        try:
            fdst = open(data_path, "wb" if is_img else "r+b")
        except PermissionError:
            fsrc.close()
            xc["state"] = "error"
            xc["msg"] = f"写目标被拒绝: {data_path} —— 需要 root（su -c 'fileshredder'）"
            return
        except OSError as e:
            fsrc.close()
            xc["state"] = "error"
            xc["msg"] = f"打不开目标 {data_path}：{getattr(e, 'strerror', None) or e}"
            return
        xc["state"], xc["stop"], xc["done"] = "running", False, 0
        xc["total"] = s_len
        xc["t0"], xc["speed"] = time.time(), 0.0
        xc["msg"] = f"复制 {s_lab} → {d_lab}"
        chunk = 1 << 20

        def worker():
            off, t_last, d_last = 0, time.time(), 0
            try:
                while off < s_len:
                    if xc["stop"]:
                        raise _SwStop()
                    n = min(chunk, s_len - off)
                    fsrc.seek(so + off)
                    data = fsrc.read(n)
                    if not data:
                        raise ValueError(f"源在 {dk_fmt_size(off)} 处提前结束（坏块？）")
                    fdst.seek(doff + off)
                    fdst.write(data)
                    off += len(data)
                    xc["done"] = off
                    now = time.time()
                    if now - t_last >= 0.25:
                        xc["speed"] = (off - d_last) / (now - t_last)
                        t_last, d_last = now, off
                fdst.flush()
                # 收尾：VMDK 写描述符；VHD 追 512B conectix 尾
                if dkind == "vmdk":
                    sectors = (off + 511) // 512
                    with open(desc_path, "w", encoding="utf-8") as dfh:
                        dfh.write(vmdk_desc_text(os.path.basename(data_path), sectors))
                elif dkind == "vhd":
                    fdst.seek(off)
                    fdst.write(vhd_footer_bytes(off))
                    fdst.flush()
                xc["state"] = "done"
                xc["speed"] = off / max(0.001, time.time() - xc["t0"])
                tail = {"vmdk": "（含描述符）", "vhd": "（已加 VHD 尾）"}.get(dkind, "")
                xc["msg"] = (f"完成：{dk_fmt_size(off)} 已复制{tail}，"
                             f"{dk_fmt_size(int(xc['speed']))}/s")
            except _SwStop:
                xc["state"] = "stopped"
                xc["msg"] = f"已停止（复制到 {dk_fmt_size(xc['done'])}）"
            except (OSError, ValueError) as e:
                xc["state"] = "error"
                xc["msg"] = f"复制失败: {getattr(e, 'strerror', None) or e}"
            except Exception as e:
                xc["state"] = "error"
                xc["msg"] = f"内部错误: {e!r}"
            finally:
                for fh in (fsrc, fdst):
                    try:
                        fh.close()
                    except OSError:
                        pass

        threading.Thread(target=worker, daemon=True).start()

    def xc_cycle(field, what="disk"):
        """D 只换磁盘（分区归零）；P 只换分区"""
        xc = XC
        if xc["state"] == "running":
            xc["msg"] = "复制中不能换目标"
            return
        f = "src" if field == 0 else "dst"
        kind = xc[f + "_kind"]
        if kind == "image":
            xc["msg"] = "镜像是文件，不是磁盘/分区（TAB 到该字段直接敲路径，或 S 换类型）"
            return
        if what == "disk":
            n = max(1, len(DK["disks"]))
            xc[f + "_disk"] = (xc[f + "_disk"] + 1) % n
            xc[f + "_part"] = 0
        elif kind == "part":
            parts, _ = xc_parts(xc[f + "_disk"])
            xc[f + "_part"] = (xc[f + "_part"] + 1) % max(1, len(parts))
        else:
            xc["msg"] = "这一侧是整盘，没有分区可换（S 换成 分区）"
            return
        xc["confirm"] = False
        xc["state"] = "idle"
        xc["done"] = 0
        xc["msg"] = "已切换"

    def part_open(kind, msg=""):
        nonlocal mode, dirty
        PM["sel"], PM["msg"], PM["pre"] = 0, msg, kind
        DK["pt_msg"] = ""
        pt_refresh()
        mode = MODE_PARTMNGR
        dirty = True

    def root_launch(sub, item):
        lvl0 = list(DK_TREE.keys())
        top = lvl0[max(0, min(DK["root_sel"], len(lvl0) - 1))]
        if top == "磁盘数据":
            if sub.startswith("创建虚拟机磁盘"):
                fmt = (item or "").split("（")[0].strip().lower()
                if fmt not in ("vmdk", "vhd", "raw", "img"):
                    fmt = "vmdk"
                open_tool_dialog("vdisk", fmt)
                return
            xc_open(sub, item)
            return
        if item and item.startswith("整盘"):
            sw_open("all", "random" if "随机" in item else "zero")
            return
        if item and item.startswith("未分配"):
            sw_open("free", "random" if "随机" in item else "zero")
            return
        if item and item.startswith("创建"):
            part_open("create")
        elif item and item.startswith("删除"):
            part_open("delete")
        elif item and item.startswith("重命名"):
            part_open("rename")
        elif item and item.startswith("设置分区大小"):
            part_open("resize")
        elif item and item.startswith("设置MBR"):
            part_open("mbr")
        elif item and item.startswith("刷新MBR"):
            part_open("refresh")
        elif item and item.startswith("切换"):
            part_open("label")
        else:
            dk_scan_disks()
            DK["state"] = "idle"
            DK["cells"], DK["ncells"], DK["off"] = [], 0, 0
            DK["bad"], DK["bad_offsets"] = 0, []
            DK["confirm"], DK["msg"] = False, ""
            nonlocal mode, dirty
            mode = MODE_DISK
            dirty = True

    # ---------------- Tools：GoTTY / File Browser ----------------
    SV = {"items": [], "sel": 0, "msg": ""}
    TD = {"kind": "", "title": "", "fields": [], "sel": 0, "note": "",
          "hint": "", "cb": None}

    def sv_spawn(name, argv, url):
        try:
            p0 = subprocess.Popen(argv, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL,
                                  start_new_session=True, cwd=current_pwd)
        except (OSError, ValueError) as e:
            return f"启动失败: {e}"
        SV["items"].append({"name": name, "pid": p0.pid, "url": url,
                            "argv": [str(x) for x in argv], "proc": p0})
        SV["sel"] = len(SV["items"]) - 1
        return ""

    def sv_kill(idx):
        if not (0 <= idx < len(SV["items"])):
            return "没有选中服务"
        it = SV["items"][idx]
        try:
            os.kill(it["pid"], signal.SIGTERM)
        except OSError as e:
            return f"停止失败: {e}"
        time.sleep(0.15)
        if it["proc"].poll() is None:
            try:
                os.kill(it["pid"], signal.SIGKILL)
            except OSError:
                pass
        SV["items"].pop(idx)
        return f"已停止 {it['name']}（PID {it['pid']}）"

    def open_services(msg=""):
        nonlocal mode, dirty
        SV["msg"] = msg
        SV["sel"] = max(0, min(SV["sel"], max(0, len(SV["items"]) - 1)))
        mode = MODE_SERVICES
        dirty = True

    def vmdk_desc_text(flat_name, sectors, cid=None):
        """monolithicFlat 描述符（VMware/VirtualBox 都能直接挂）"""
        cid = cid or ("%08x" % (secrets.randbits(32)))
        # 几何按 CHS 向上取整（与 vmware-vdiskmanager 一致）：向下取整会让
        # cyl×16×63 < sectors，按几何算容量的工具会少认几十个扇区
        cyl = max(1, (sectors + 16 * 63 - 1) // (16 * 63))
        return ("# Disk DescriptorFile\n"
                "version=1\n"
                f"CID={cid}\n"
                "parentCID=ffffffff\n"
                'createType="monolithicFlat"\n'
                "\n"
                "# Extent description\n"
                f'RW {sectors} FLAT "{flat_name}" 0\n'
                "\n"
                "# The Disk Data Base\n"
                "#DDB\n"
                'ddb.virtualHWVersion = "4"\n'
                f'ddb.geometry.cylinders = "{cyl}"\n'
                'ddb.geometry.heads = "16"\n'
                'ddb.geometry.sectors = "63"\n'
                'ddb.adapterType = "ide"\n')

    def vhd_pad_size(total_bytes):
        """VHD 要按 CHS 几何补齐：qemu/部分实现按 cyl×heads×spt×512 认容量"""
        sectors = max(1, (total_bytes + 511) // 512)
        if sectors > 65535 * 16 * 63:
            return 65535 * 16 * 255 * 512
        heads, sec = 16, 63
        cyl = (sectors + heads * sec - 1) // (heads * sec)
        return max(512, cyl * heads * sec * 512)

    def vhd_footer_bytes(total_bytes, disk_type=2):
        """固定 VHD 的 512 字节尾部（conectix）"""
        total_bytes = vhd_pad_size(total_bytes)
        sectors = total_bytes // 512
        if sectors > 65535 * 16 * 63:
            cyl, heads, sec = 65535, 16, 255
        else:
            heads, sec = 16, 63
            cyl = max(1, sectors // (heads * sec))
        stamp = int(time.time()) - 946684800          # 2000-01-01 起算
        f = bytearray(512)
        f[0:8] = b"conectix"
        f[8:12] = (2).to_bytes(4, "big")               # features
        f[12:16] = (0x00010000).to_bytes(4, "big")     # version
        f[16:24] = (0xFFFFFFFFFFFFFFFF).to_bytes(8, "big")   # dataOffset
        f[24:28] = stamp.to_bytes(4, "big")
        f[28:32] = b"FHSD"                            # creator app
        f[32:36] = (0x00010000).to_bytes(4, "big")
        f[36:40] = b"Wi2k"                            # host os
        f[40:48] = total_bytes.to_bytes(8, "big")     # original size
        f[48:56] = total_bytes.to_bytes(8, "big")     # current size
        f[56:58] = cyl.to_bytes(2, "big")
        f[58] = heads
        f[59] = sec
        f[60:64] = (disk_type).to_bytes(4, "big")     # 2 = fixed
        f[68:84] = b"fileshredder-tui".ljust(16, b"\0")[:16]
        f[64:68] = b"\0\0\0\0"                          # checksum 先清零
        csum = (~sum(f)) & 0xFFFFFFFF                   # 字节累加，不是 32 位单词
        f[64:68] = csum.to_bytes(4, "big")
        return bytes(f)

    def create_vdisk(vals):
        """按表单创建空虚拟磁盘：vmdk（flat 描述符）/ vhd（固定）/ raw"""
        fmt = (vals.get("fmt") or "vmdk").strip().lower().lstrip(".")
        if fmt not in ("vmdk", "vhd", "raw", "img"):
            raise ValueError("格式只能是 vmdk / vhd / raw")
        try:
            mb = int(float(vals.get("size") or "0"))
        except ValueError:
            raise ValueError("大小要填数字（单位 MB）")
        if mb <= 0:
            raise ValueError("大小必须大于 0 MB")
        out = (vals.get("out") or "").strip()
        if not out:
            raise ValueError("输出路径是空的")
        out = os.path.abspath(os.path.expanduser(out))
        parent = os.path.dirname(out)
        if not os.path.isdir(parent):
            raise ValueError(f"目录不存在: {parent}")
        size = mb * 1024 * 1024
        size = (size + 511) // 512 * 512
        alloc = (vals.get("alloc") or "n").strip().lower()
        alloc = alloc in ("y", "yes", "1", "是", "true", "on")

        def prep_file(fh, want_bytes, do_alloc):
            """do_alloc=True 立刻占盘（fallocate 优先，失败就整块写 0）；否则只 truncate 稀疏"""
            fh.truncate(want_bytes)
            if not do_alloc:
                return "稀疏（按需增长）"
            try:
                os.posix_fallocate(fh.fileno(), 0, want_bytes)
                return "已立即分配"
            except (AttributeError, OSError):
                pass
            fh.seek(0)
            left = want_bytes
            while left > 0:
                n = min(8 << 20, left)
                fh.write(b"\x00" * n)
                left -= n
            return "已立即分配（写 0 兜底）"

        if fmt in ("raw", "img"):
            with open(out, "w+b") as f:
                mode = prep_file(f, size, alloc)
            return f"已创建 RAW {out}（{mb} MB，{mode}）"
        if fmt == "vmdk":
            if not out.lower().endswith(".vmdk"):
                out = os.path.splitext(out)[0] + ".vmdk"
            stem = out[:-5]
            flat = os.path.basename(stem) + "-flat.vmdk"
            with open(os.path.join(os.path.dirname(out), flat), "w+b") as f:
                mode = prep_file(f, size, alloc)
            with open(out, "w", encoding="utf-8") as f:
                f.write(vmdk_desc_text(flat, size // 512))
            return f"已创建 VMDK {out} + {flat}（{mb} MB，monolithicFlat，{mode}）"
        if not out.lower().endswith(".vhd"):
            out = os.path.splitext(out)[0] + ".vhd"
        size = vhd_pad_size(size)
        with open(out, "w+b") as f:
            mode = prep_file(f, size, alloc)
            f.seek(size)
            f.write(vhd_footer_bytes(size))
            f.flush()
        return f"已创建 VHD {out}（{mb} MB，固定大小，{mode}，CHS 补齐到 {size // 512} 扇区）"

    def html_export_tree(vals):
        """把目录树导成一个自包含 HTML（DG 的「导出文件列表」）"""
        root = (vals.get("root") or current_pwd).strip() or current_pwd
        root = os.path.abspath(os.path.expanduser(root))
        if not os.path.isdir(root):
            raise ValueError(f"不是目录: {root}")
        try:
            depth = int(vals.get("depth") or "4")
        except ValueError:
            raise ValueError("深度要填整数")
        depth = max(0, min(12, depth))
        out = (vals.get("out") or "").strip()
        if not out:
            raise ValueError("输出文件是空的")
        out = os.path.abspath(os.path.expanduser(out))
        rows, nfile, ndir = [], 0, 0

        def walk(d, lvl, rel):
            nonlocal nfile, ndir
            if lvl > depth:
                return
            try:
                names = sorted(os.listdir(d), key=lambda x: (not os.path.isdir(os.path.join(d, x)), x.lower()))
            except OSError as e:
                rows.append(f'<tr><td colspan="4" class="err">读不了 {esc_html(d)}：{esc_html(str(e))}</td></tr>')
                return
            for nm in names:
                fp = os.path.join(d, nm)
                is_dir = os.path.isdir(fp)
                try:
                    st = os.stat(fp)
                except OSError:
                    st = None
                icon = file_icon(nm, is_dir, False)
                desc = "文件夹" if is_dir else file_type_desc(nm, False, False,
                                                              bool(st and st.st_mode & 0o111))
                size = "" if is_dir else human_size(st.st_size if st else 0)
                mt = time.strftime("%Y-%m-%d %H:%M",
                                   time.localtime(st.st_mtime if st else 0))
                pad = "&nbsp;" * (lvl * 6)
                cls = "dir" if is_dir else "file"
                rows.append(f'<tr class="{cls}"><td>{pad}{esc_html(icon)} {esc_html(nm)}</td>'
                            f'<td>{esc_html(desc)}</td><td class="n">{esc_html(size)}</td>'
                            f'<td class="n">{mt}</td></tr>')
                if is_dir:
                    ndir += 1
                    walk(fp, lvl + 1, rel + nm + "/")
                else:
                    nfile += 1

        walk(root, 0, "")
        doc = ('<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">'
               f"<title>文件树 · {esc_html(root)}</title>"
               "<style>body{font:14px/1.5 monospace;background:#1e1e1e;color:#ddd;margin:24px}"
               "h1{font-size:16px;color:#9cdcfe}table{border-collapse:collapse;width:100%}"
               "td{padding:2px 10px;border-bottom:1px solid #333}"
               ".dir{color:#dcb67a}.file{color:#ddd}.n{text-align:right;color:#aaa}"
               ".err{color:#f88}.k{color:#777}</style></head><body>"
               f"<h1>{esc_html(root)}</h1>"
               f'<div class="k">生成于 {time.strftime("%Y-%m-%d %H:%M:%S")} · '
               f"最大深度 {depth} · 目录 {ndir} / 文件 {nfile}</div><table>"
               + "\n".join(rows) + "</table></body></html>\n")
        try:
            with open(out, "w", encoding="utf-8") as fh:
                fh.write(doc)
        except OSError as e:
            raise ValueError(f"写不出去 {out}：{e}")
        return f"已导出 {nfile} 个文件 / {ndir} 个目录 → {out}"

    def esc_html(t):
        return (str(t).replace("&", "&amp;").replace("<", "&lt;")
                .replace(">", "&gt;").replace('"', "&quot;"))

    def open_tool_dialog(kind, fmt=""):
        nonlocal mode, dirty
        TD["kind"] = kind
        TD["sel"] = 0
        TD["note"] = ""
        if kind == "advopen":
            TD["title"] = "高级打开方式（自选程序 + 启动参数）"
            TD["hint"] = ("参数里写 {} 就是目标路径（可写多个）；不写就自动接在最后。"
                          "「等待退出」填 n 表示甩出去不管")
            TD["fields"] = [
                {"k": "prog", "lab": "程序（TAB 浏览）", "val": "", "cur": 0},
                {"k": "argstr", "lab": "启动参数", "val": "", "cur": 0},
                {"k": "cwd", "lab": "工作目录", "val": current_pwd,
                 "cur": len(current_pwd)},
                {"k": "wait", "lab": "等待退出(y/n)", "val": "y", "cur": 1},
            ]
            TD["cb"] = None
            TD["note"] = ""
            mode = MODE_TOOLDLG
            dirty = True
            return
        if kind == "html":
            TD["title"] = "导出文件树为 HTML（对应 DG「导出文件列表」）"
            TD["hint"] = ("递归当前目录生成自包含 HTML（深色表格，带图标/类型/大小/时间）；"
                          "深度 0 = 只列当前层")
            TD["fields"] = [
                {"k": "root", "lab": "起始目录（TAB 浏览）", "val": current_pwd,
                 "cur": len(current_pwd)},
                {"k": "depth", "lab": "最大深度", "val": "4", "cur": 1},
                {"k": "out", "lab": "输出文件", "val": os.path.join(current_pwd, "filetree.html"),
                 "cur": 0},
            ]
            TD["cb"] = None
            mode = MODE_TOOLDLG
            dirty = True
            return
        if kind == "vdisk":
            TD["title"] = "创建虚拟机磁盘（VMDK / VHD / RAW）"
            TD["hint"] = ("VMDK 走 monolithicFlat：生成 .vmdk 描述符 + -flat.vmdk 数据文件；"
                          "VHD 是固定大小（末尾 512B conectix 尾）。"
                          "「立即腾出对应空间」= DG 同款复选框：y 现在就把整块空间划给它"
                          "（fallocate，失败退回写 0），n 只建稀疏文件、空间先留着")
            TD["fields"] = [
                {"k": "fmt", "lab": "格式(vmdk/vhd/raw)", "val": fmt or "vmdk",
                 "cur": len(fmt or "vmdk")},
                {"k": "size", "lab": "大小(MB)", "val": "4096", "cur": 4},
                {"k": "out", "lab": "输出路径", "val": os.path.join(current_pwd, "vmdisk.vmdk"),
                 "cur": 0},
                {"k": "alloc", "lab": "立即腾出对应空间(y/n)", "val": "n", "cur": 1},
            ]
            TD["cb"] = None
            mode = MODE_TOOLDLG
            dirty = True
            return
        if kind == "gotty":
            TD["title"] = "启动 GoTTY（网页终端）"
            TD["hint"] = ("gotty [额外] -p 端口 -a 地址 程序 参数；"
                          "浏览器打开后就是一个交互终端，-w 可写")
            TD["fields"] = [
                {"k": "prog", "lab": "程序（TAB 浏览）", "val": "bash", "cur": 4},
                {"k": "argstr", "lab": "程序参数", "val": "-i", "cur": 2},
                {"k": "port", "lab": "端口", "val": "8081", "cur": 4},
                {"k": "addr", "lab": "监听地址", "val": "0.0.0.0", "cur": 7},
                {"k": "extra", "lab": "额外参数(可空)", "val": "-w", "cur": 2},
            ]
            TD["cb"] = _gotty_cb
        else:
            TD["title"] = "启动 File Browser（网页文件浏览器）"
            TD["hint"] = ("filebrowser -r 根目录 -p 端口 -a 地址；"
                          "首次启动会自己建数据库和 admin 账号")
            TD["fields"] = [
                {"k": "root", "lab": "根目录（TAB 浏览）", "val": current_pwd,
                 "cur": len(current_pwd)},
                {"k": "port", "lab": "端口", "val": "8080", "cur": 4},
                {"k": "addr", "lab": "监听地址", "val": "0.0.0.0", "cur": 7},
                {"k": "extra", "lab": "额外参数(可空，例 --noauth)", "val": "",
                 "cur": 0},
            ]
            TD["cb"] = _fb_cb
        mode = MODE_TOOLDLG
        dirty = True

    TP = {"kind": "prog", "path": "", "filter": "", "cur": 0, "sel": 0,
          "msg": ""}

    def tp_progs():
        flt = TP["filter"].strip().lower()
        allp = system_programs()
        if not flt:
            return allp[:]
        return [(n, f) for (n, f) in allp if flt in n.lower()]

    def tp_dirs():
        try:
            names = sorted(os.listdir(TP["path"]))
        except OSError:
            return []
        out = []
        for n in names:
            fp = os.path.join(TP["path"], n)
            if os.path.isdir(fp) and os.access(fp, os.R_OK | os.X_OK):
                out.append((n, fp))
        return out

    def open_tool_pick(kind):
        nonlocal mode, dirty
        TP["kind"] = kind
        TP["filter"] = ""
        TP["cur"] = 0
        TP["sel"] = 0
        TP["msg"] = ""
        TP["path"] = (TD["fields"][0]["val"].strip() if kind == "dir" else "")
        if kind == "dir":
            if not os.path.isdir(TP["path"]):
                TP["path"] = current_pwd
            else:
                TP["path"] = os.path.abspath(TP["path"])
        mode = MODE_TOOLPICK
        dirty = True

    def tp_apply(dir_mode):
        """把选中的程序 / 目录写回 Tools 弹窗字段"""
        nonlocal mode, dirty
        if dir_mode:
            TD["fields"][0]["val"] = TP["path"]
            TD["fields"][0]["cur"] = len(TP["path"])
        else:
            progs = tp_progs()
            idx = TP["sel"] - 1
            if not (0 <= idx < len(progs)):
                TP["msg"] = "先选一个程序"
                return
            full = progs[idx][1]
            TD["fields"][0]["val"] = shlex.quote(full) if " " in full else full
            TD["fields"][0]["cur"] = len(TD["fields"][0]["val"])
        mode = MODE_TOOLDLG
        dirty = True

    TERMUX_LOGIN = "/data/data/com.termux/files/usr/bin/login"
    TERM_ARGS = {
        "xfce4-terminal": [("working-directory",
                            lambda d: ["--working-directory", d])],
        "qterminal": [("workdir", lambda d: ["--workdir", d]),
                      ("--dir", lambda d: ["--dir=" + d])],
        "konsole": [("workdir", lambda d: ["--workdir", d])],
        "gnome-terminal": [("working-directory",
                            lambda d: ["--working-directory", d])],
        "mate-terminal": [("working-directory",
                           lambda d: ["--working-directory", d])],
        "terminator": [("working-directory",
                        lambda d: ["--working-directory", d])],
        "tilix": [("working-directory",
                   lambda d: ["--working-directory", d])],
        "lxterminal": [("working-directory",
                        lambda d: ["--working-directory=" + d])],
        "kitty": [("directory", lambda d: ["--directory", d])],
        "alacritty": [("working-directory",
                       lambda d: ["--working-directory", d])],
        "xterm": [(None, lambda d: [])],
    }
    TERM_PROBE = {}

    TERM_NAMES = ("qterminal", "xfce4-terminal", "xfce4-terminal-",
                  "konsole", "gnome-terminal", "mate-terminal", "tilix",
                  "terminator", "lxterminal", "kitty", "alacritty", "urxvt",
                  "wezterm", "st-", "xterm")

    def detect_terminal_env():
        """沿 /proc 父进程链往上爬，看这个程序到底是被谁拉起来的"""
        chain = []
        pid = os.getpid()
        for _ in range(16):
            try:
                with open(f"/proc/{pid}/stat", "r", errors="replace") as f0:
                    fields = f0.read().rsplit(")", 1)[-1].split()
                ppid = int(fields[1])
            except (OSError, ValueError, IndexError):
                break
            if ppid <= 1:
                break
            try:
                with open(f"/proc/{ppid}/comm", "r", errors="replace") as f1:
                    comm = f1.read().strip()
            except OSError:
                break
            chain.append(comm)
            low = comm.lower()
            for n in TERM_NAMES:
                if low.startswith(n):
                    return {"kind": "desktop", "name": n.rstrip("-"),
                            "comm": comm, "chain": chain}
            if "termux" in low:
                return {"kind": "termux", "name": comm, "comm": comm,
                        "chain": chain}
            pid = ppid
        return {"kind": "", "name": "", "comm": "", "chain": chain}

    def _in_termux():
        if os.environ.get("TERMUX_VERSION"):
            return True
        prefix = os.environ.get("PREFIX", "")
        return prefix.startswith("/data/data/com.termux")

    def _term_supports(bin, token):
        """跑一次 --help 看这个终端认不认某个开关（按 bin+token 缓存）"""
        ck = (bin, token)
        if ck in TERM_PROBE:
            return TERM_PROBE[ck]
        ok = False
        if token:
            try:
                r0 = subprocess.run([bin, "--help"], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=3,
                                    text=True, errors="replace")
                ok = token in (r0.stdout or "")
            except (OSError, subprocess.SubprocessError):
                ok = False
        TERM_PROBE[ck] = ok
        return ok

    def term_extra(bin_name, d):
        """按这个终端的 --help 挑一种它认的「带目录」写法，认不出就给空参数"""
        for token, argf in TERM_ARGS.get(bin_name, []):
            if token is None:
                return argf(d)
            if _term_supports(bin_name, token):
                return argf(d)
        return []

    def _pick_terminal():
        env_term = os.environ.get("TERMINAL", "").strip()
        cands = []
        if env_term:
            cands.append(os.path.basename(env_term))
        cands += ["qterminal", "xfce4-terminal", "konsole", "gnome-terminal",
                  "mate-terminal", "terminator", "tilix", "lxterminal",
                  "kitty", "alacritty", "xterm"]
        for n in cands:
            if n in TERM_ARGS and shutil.which(n):
                return n
        return ""

    def open_terminal_here():
        """当前目录丢进新终端：Termux 走 RunCommandService，桌面走各终端的 --workdir"""
        nonlocal dirty
        d = current_pwd
        # 先看有没有图形桌面：Termux + Termux:X11（XFCE）里跑，也走 qterminal 那条
        det = detect_terminal_env()
        has_display = bool(os.environ.get("DISPLAY")
                           or os.environ.get("WAYLAND_DISPLAY"))
        if det["kind"] == "termux":
            has_display = False          # 被 Termux 本体拉起 → 一定走 am
        desk_bin = ""
        if det["kind"] == "desktop" and shutil.which(det["name"]):
            desk_bin = det["name"]       # 用发起它的同一个终端
        elif has_display:
            desk_bin = _pick_terminal()
        if desk_bin:
            extra = term_extra(desk_bin, d)
            argv = [shutil.which(desk_bin)] + extra
            try:
                p0 = subprocess.Popen(argv, stdin=subprocess.DEVNULL,
                                      stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL,
                                      start_new_session=True, cwd=d)
            except OSError as e:
                set_status(f"启动 {desk_bin} 失败: {e}")
                return
            time.sleep(0.4)
            if p0.poll() not in (None, 0):
                set_status(f"{desk_bin} 退出了（rc={p0.returncode}），"
                           f"可能不认这个参数: {' '.join(extra) or '(无参数)'}")
                return
            where = f"（检测到发起终端：{det['comm']}）" if det["comm"] else ""
            if extra:
                set_status(f"已在 {desk_bin}{where} 新窗口打开: {d}")
            else:
                set_status(f"已在 {desk_bin}{where} 新窗口打开"
                           f"（它没有 --workdir 类参数，cwd 已继承 {d}）")
            dirty = True
            return

        if _in_termux():
            am = shutil.which("am") or "/system/bin/am"
            login = TERMUX_LOGIN
            prefix = os.environ.get("PREFIX", "")
            if prefix and os.path.exists(os.path.join(prefix, "bin", "login")):
                login = os.path.join(prefix, "bin", "login")
            argv = [am, "startservice", "--user", "0", "-n",
                    "com.termux/com.termux.app.RunCommandService",
                    "-a", "com.termux.RUN_COMMAND",
                    "--es", "com.termux.RUN_COMMAND_PATH", login,
                    "--es", "com.termux.RUN_COMMAND_WORKDIR", d,
                    "--ez", "com.termux.RUN_COMMAND_BACKGROUND", "false"]
            try:
                r0 = subprocess.run(argv, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=8,
                                    text=True, errors="replace")
            except (OSError, subprocess.SubprocessError) as e:
                set_status(f"调 am 失败: {e}")
                return
            out = (r0.stdout or "").strip().replace("\n", " ")
            if r0.returncode != 0 or "Error" in out or "Exception" in out:
                hint = ""
                if "permission" in out.lower():
                    hint = ("；要给 Termux 开 RUN_COMMAND 权限，"
                            "并在 ~/.termux/termux.properties 里设 allow-external-apps=true")
                set_status(f"打开失败: {out[:120] or 'am 返回 ' + str(r0.returncode)}"
                           + hint)
            else:
                who = (f"（检测到发起终端：{det['comm']}）" if det["comm"] else "")
                set_status(f"已在新 Termux 会话打开{who}: {d}")
            dirty = True
            return

        if not has_display:
            set_status("既没有图形会话（DISPLAY/WAYLAND_DISPLAY 都没设），"
                       "也没在 Termux 里，没法开新终端")
            dirty = True
            return

        bin_name = _pick_terminal()
        if not bin_name:
            set_status("没找到可用终端（qterminal / xfce4-terminal / konsole / xterm 都不在 PATH）")
            dirty = True
            return
        extra = term_extra(bin_name, d)
        argv = [shutil.which(bin_name)] + extra
        try:
            p0 = subprocess.Popen(argv, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL,
                                  start_new_session=True, cwd=d)
        except OSError as e:
            set_status(f"启动 {bin_name} 失败: {e}")
            return
        time.sleep(0.4)
        if p0.poll() not in (None, 0):
            set_status(f"{bin_name} 退出了（rc={p0.returncode}），"
                       f"可能不认这个参数: {' '.join(extra) or '(无参数)'}")
            return
        if extra:
            set_status(f"已在 {bin_name} 新窗口打开: {d}")
        else:
            set_status(f"已在 {bin_name} 新窗口打开（它没有 --workdir 类参数，"
                       f"cwd 已继承 {d}）")
        dirty = True

    def _port_of(v):
        try:
            p0 = int(str(v).strip())
        except ValueError:
            raise ValueError("端口要写数字，比如 8080")
        if not (1 <= p0 <= 65535):
            raise ValueError("端口范围 1-65535")
        return p0

    def _gotty_cb(f):
        b = shutil.which("gotty") or ""
        if not b:
            raise ValueError("没装 gotty：从 github.com/yudai/gotty/releases 拿 arm64 静态包，"
                             "或 go install github.com/yudai/gotty@latest")
        port = _port_of(f["port"])
        addr = f["addr"].strip() or "0.0.0.0"
        prog = shlex.split(f["prog"].strip() or "sh")
        args = shlex.split(f["argstr"].strip())
        extra = shlex.split(f["extra"].strip())
        argv = [b] + extra + ["-p", str(port), "-a", addr] + prog + args
        host = "<本机IP>" if addr in ("0.0.0.0", "") else addr
        return (f"GoTTY（{os.path.basename(prog[0])}）", argv,
                f"http://{host}:{port}")

    def _fb_cb(f):
        b = shutil.which("filebrowser") or ""
        if not b:
            raise ValueError("没装 filebrowser：github.com/filebrowser/filebrowser "
                             "的 releases 下 linux-arm64，或 go install "
                             "github.com/filebrowser/filebrowser@latest")
        root = f["root"].strip() or current_pwd
        if not os.path.isdir(root):
            raise ValueError(f"根目录不存在: {root}")
        port = _port_of(f["port"])
        addr = f["addr"].strip() or "0.0.0.0"
        extra = shlex.split(f["extra"].strip())
        argv = [b, "-r", root, "-p", str(port), "-a", addr] + extra
        host = "<本机IP>" if addr in ("0.0.0.0", "") else addr
        return (f"File Browser（{os.path.basename(root) or '/'}）", argv,
                f"http://{host}:{port}")

    # ---------------- 标签页 ----------------
    def tab_title(i):
        d = tabs[i] if i < len(tabs) and tabs[i] else None
        if d and (d.get("name") or "").strip():
            return d["name"]
        path = (d["cwd"] if d else (current_pwd if i == tab_idx else "/"))
        return os.path.basename(path.rstrip("/")) or path

    def tab_color(i):
        d = tabs[i] if i < len(tabs) and tabs[i] else None
        try:
            c = int(d.get("color", 0)) if d else 0
        except (TypeError, ValueError):
            c = 0
        return c if 0 <= c < len(TAB_COLOR_NAMES) else 0

    def tab_attr(i, active):
        attr = curses.A_NORMAL
        c = tab_color(i)
        if c and curses.has_colors():
            try:
                attr |= curses.color_pair(TAB_COLOR_PAIRS[c])
            except curses.error:
                pass
        return attr | (curses.A_REVERSE | curses.A_BOLD if active else 0)

    def tab_snapshot():
        nonlocal tabs
        prev = tabs[tab_idx] if tab_idx < len(tabs) and tabs[tab_idx] else {}
        tabs[tab_idx] = {
            "name": prev.get("name", ""),
            "color": prev.get("color", 0),
            "cwd": current_pwd,
            "orig": list(original_scan_entries),
            "entries": list(scan_entries),
            "cursor": cursor_idx,
            "sel": set(selected_set),
            "view": view_offset,
            "search_mode": search_mode,
            "search_kw": search_keyword,
            "matches": list(search_matches),
            "match_idx": current_match_idx,
            "nav_hist": list(nav_hist),
            "nav_idx": nav_idx,
            "nav_seen": nav_seen,
        }

    def tab_load(d):
        nonlocal current_pwd, original_scan_entries, scan_entries, cursor_idx, selected_set
        nonlocal view_offset, search_mode, search_keyword, search_matches, current_match_idx
        nonlocal nav_hist, nav_idx, nav_seen, status_msg, dirty
        current_pwd = d["cwd"]
        original_scan_entries = list(d["orig"])
        scan_entries = list(d["entries"])
        cursor_idx = d["cursor"] if d["entries"] else 0
        selected_set = set(d["sel"])
        view_offset = d["view"]
        search_mode = d["search_mode"]
        search_keyword = d["search_kw"]
        search_matches = list(d["matches"])
        current_match_idx = d["match_idx"]
        nav_hist = list(d["nav_hist"])
        nav_idx = d["nav_idx"]
        nav_seen = d["nav_seen"]
        status_msg = ""
        dirty = True
        if not scan_entries:
            rescan_directory()

    def switch_tab(i):
        nonlocal tab_idx
        if not tabs or i < 0 or i >= len(tabs) or i == tab_idx:
            return
        tab_snapshot()
        tab_idx = i
        tab_load(tabs[i])

    def new_tab(path=None):
        nonlocal tabs, tab_idx, dirty
        if len(tabs) >= 9:
            set_status("最多 9 个标签页")
            return
        tab_snapshot()
        target = os.path.abspath(os.path.expanduser(path)) if path else current_pwd
        if not os.path.isdir(target):
            target = current_pwd
        tabs.append({
            "name": "", "color": 0,
            "cwd": target, "orig": [], "entries": [], "cursor": 0, "sel": set(),
            "view": 0, "search_mode": False, "search_kw": "", "matches": [],
            "match_idx": 0, "nav_hist": [target], "nav_idx": 0, "nav_seen": target,
        })
        tab_idx = len(tabs) - 1
        tab_load(tabs[tab_idx])
        rescan_directory()
        set_status(f"新建标签页 {tab_idx + 1}/{len(tabs)}: {target}")

    def close_tab():
        nonlocal tabs, tab_idx
        if len(tabs) <= 1:
            set_status("只剩一个标签页，无法关闭")
            return
        tabs.pop(tab_idx)
        if tab_idx >= len(tabs):
            tab_idx = len(tabs) - 1
        tab_load(tabs[tab_idx])
        set_status(f"已关闭，剩余 {len(tabs)} 个标签页")

    def open_tab_rename():
        nonlocal tab_name_buf, tab_name_cur, mode, dirty
        tab_name_buf = tab_title(tab_idx)
        tab_name_cur = len(tab_name_buf)
        mode = MODE_TABNAME
        dirty = True

    def apply_tab_rename():
        nonlocal mode, dirty
        nm = tab_name_buf.strip()
        if tab_idx < len(tabs) and tabs[tab_idx]:
            tabs[tab_idx]["name"] = nm
        else:
            tabs[tab_idx] = tabs[tab_idx] or {}
            tabs[tab_idx]["name"] = nm
        mode = MODE_LIST
        set_status(f"标签页 {tab_idx + 1} 重命名为: {nm}" if nm
                   else f"标签页 {tab_idx + 1} 恢复默认名称")
        dirty = True

    def tab_cycle_color(step=1):
        nonlocal dirty
        if tab_idx >= len(tabs):
            return
        if tabs[tab_idx] is None:
            tab_snapshot()
        cur = tab_color(tab_idx)
        newc = (cur + step) % len(TAB_COLOR_NAMES)
        tabs[tab_idx]["color"] = newc
        set_status(f"标签页 {tab_idx + 1} 颜色: {TAB_COLOR_NAMES[newc]}")
        dirty = True

    def close_specific_tab(i):
        nonlocal tabs, tab_idx
        if len(tabs) <= 1:
            set_status("只剩一个标签页，无法关闭")
            return
        if i == tab_idx:
            close_tab()
            return
        tabs.pop(i)
        if i < tab_idx:
            tab_idx -= 1
        set_status(f"已关闭标签页 {i + 1}，剩余 {len(tabs)} 个")

    def next_tab():
        switch_tab((tab_idx + 1) % len(tabs))

    def prev_tab():
        switch_tab((tab_idx - 1) % len(tabs))

    # ---------------- 选择集助手 ----------------
    def select_all_entries():
        nonlocal dirty
        selected_set.clear()
        for i, e in enumerate(original_scan_entries):
            if not e.get("is_parent_link"):
                selected_set.add(i)
        set_status(f"已全选 {len(selected_set)} 项")
        dirty = True

    def clear_selection():
        nonlocal dirty
        selected_set.clear()
        set_status("已清空选择")
        dirty = True

    def invert_selection():
        nonlocal dirty
        selected_set.clear()
        for i, e in enumerate(original_scan_entries):
            if not e.get("is_parent_link"):
                selected_set.add(i)
        set_status(f"已反选，当前选中 {len(selected_set)} 项")
        dirty = True

    def clear_clipboard():
        nonlocal clip_items, clip_mode, dirty
        clip_items = []
        clip_mode = ""
        set_status("剪贴板已清空")
        dirty = True

    def open_folder_props():
        """当前所在文件夹的属性（含递归大小/条目数/分区剩余）"""
        nonlocal prop_text, prop_title, prop_path, prop_off, prop_msg, mode, dirty
        target = current_pwd
        prop_text = props_lines([target])
        prop_title = os.path.basename(target.rstrip("/")) or target
        prop_path = target
        prop_off = 0
        prop_msg = ""
        mode = MODE_PROPS
        dirty = True

    def refresh_after_options():
        """显示选项变化后：其他标签页作废，当前目录重扫"""
        nonlocal tabs, dirty
        for i in range(len(tabs)):
            if tabs[i] is not None and i != tab_idx:
                tabs[i]["entries"] = []
                tabs[i]["orig"] = []
        rescan_directory()
        set_status("显示选项已保存并生效")
        dirty = True

    def open_foldopts():
        nonlocal mode, foldopts_idx, foldopts_note, dirty
        mode = MODE_FOLDOPTS
        foldopts_idx = 0
        foldopts_note = ""
        dirty = True

    def foldopt_value_text(key, kind):
        if kind == "cycle":
            return SORT_LABELS.get(PREFS.get(key, "name"), "名称")
        return "ON " if PREFS.get(key) else "OFF"

    def foldopt_toggle(key, kind, step=1):
        nonlocal foldopts_note, dirty
        if kind == "cycle":
            cur = PREFS.get(key, "name")
            if cur not in SORT_KEYS:
                cur = "name"
            PREFS[key] = SORT_KEYS[(SORT_KEYS.index(cur) + step) % len(SORT_KEYS)]
            foldopts_note = f"排序方式 → {SORT_LABELS[PREFS[key]]}"
        else:
            PREFS[key] = not bool(PREFS.get(key))
            foldopts_note = f"{key} → {'ON' if PREFS[key] else 'OFF'}"
        save_prefs()
        refresh_after_options()

    def foldopts_reset():
        nonlocal foldopts_note, dirty
        for key in ("show_hidden", "hide_ext", "dirs_first", "sort_key",
                    "sort_reverse", "show_size", "show_mtime", "show_perm"):
            PREFS[key] = DEFAULT_PREFS[key]
        save_prefs()
        refresh_after_options()
        foldopts_note = "已恢复默认显示选项"
        dirty = True

    def open_menu(i=0):
        nonlocal mode, menu_idx, menu_sel, dirty
        menu_idx = max(0, min(len(MENUS) - 1, i))
        menu_sel = 0
        mode = MODE_MENU
        dirty = True

    # ---------- Edit ▸ 使用 ClamAV 扫描（只在选中文件夹时出现）----------
    CV = {
        "targets": [], "files": [], "roots": [], "idx": 0, "total": 0,
        "state": "idle", "engine": "", "bin": "", "found": [], "msg": "",
        "stop": False, "t0": 0.0, "cur": "", "off": 0, "bytes": 0, "proc": None,
        "trunc": False, "errors": 0, "bulk": False, "cmd": "", "_seen": None,
        "walked": 0, "chunk": 0, "batch_i": 0, "batch_n": 0, "painted": 0.0,
        "fallback": False, "diag": "",
    }

    XFER = {
        "active": False, "phase": "idle", "kind": "copy", "paths": [], "dest": "",
        "scan_files": 0, "scan_bytes": 0, "total_files": 0, "total_bytes": 0,
        "done_files": 0, "done_bytes": 0, "speed": 0.0, "eta": 0,
        "current": "", "paused": False, "cancel": False, "minimized": False,
        "msg": "", "errors": [], "t0": 0.0, "painted": 0.0, "notified": False,
        "_sp_t": 0.0, "_sp_b": 0,
    }

    def clam_collect(paths, cap=200000, cv=None):
        """展开目标（跑在后台线程）：文件夹递归、文件直取；边扫边把进度写回 cv"""
        files, roots, nbytes, trunc = [], [], 0, False
        for pth in paths:
            if os.path.isdir(pth):
                roots.append(pth)
                for base, dirs, names in os.walk(pth, followlinks=False):
                    dirs[:] = [d for d in dirs
                               if not os.path.islink(os.path.join(base, d))]
                    for nm in names:
                        fp = os.path.join(base, nm)
                        try:
                            nbytes += os.path.getsize(fp)
                        except OSError:
                            pass
                        files.append(fp)
                        if cv is not None and len(files) % 200 == 0:
                            cv["walked"] = len(files)
                            cv["bytes"] = nbytes          # 让准备阶段也有数可看
                        if len(files) >= cap:
                            trunc = True
                            break
                    if trunc:
                        break
                if trunc:
                    break
            elif os.path.isfile(pth):
                roots.append(pth)
                try:
                    nbytes += os.path.getsize(pth)
                except OSError:
                    pass
                files.append(pth)
        if cv is not None:
            cv["walked"] = len(files)
            cv["bytes"] = nbytes
        return files, roots, nbytes, trunc

    def clam_parse(line):
        """clamscan / clamdscan 的输出行：'路径: 病毒名 FOUND'"""
        s2 = (line or "").strip()
        if not s2.endswith("FOUND") or ": " not in s2:
            return None
        path_part, sig = s2.rsplit(": ", 1)
        return path_part.strip(), sig[:-5].strip()

    def clam_add_found(path, sig):
        for (p0, s0) in CV["found"]:
            if p0 == path and s0 == sig:
                return
        CV["found"].append((path, sig))
        CV["off"] = 10 ** 6          # 渲染时夹到末尾，自动跟随最新一条

    def clam_feed_infected(line):
        """clamdscan 只回感染行：命中就记录，不参与进度计数"""
        got = clam_parse(line)
        if got:
            clam_add_found(*got)

    def clam_feed_line(line):
        """流式解析一行：感染行 → 记录；OK / Empty file 也算「扫完一个文件」"""
        got = clam_parse(line)
        if got:
            clam_add_found(*got)
            CV["idx"] += 1
            CV["cur"] = got[0]
            return
        s2 = (line or "").rstrip("\r\n")
        if ": " not in s2:
            return
        head, tail = s2.rsplit(": ", 1)
        tail = tail.strip()
        if tail in ("OK", "Empty file"):
            CV["idx"] += 1
            CV["cur"] = head.strip()

    def clam_run_proc(cmd, line_sink):
        """起一个子进程并把输出逐行喂给 line_sink；ESC 停止 = terminate"""
        cv = CV
        cv["cmd"] = " ".join(cmd[:4]) + (" …" if len(cmd) > 4 else "")
        try:
            pr = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True,
                                  errors="replace", bufsize=1)
        except OSError as e:
            return None, f"启动失败：{e}"
        cv["proc"] = pr
        try:
            for line in pr.stdout:
                if cv["stop"]:
                    break
                line_sink(line)
        finally:
            if cv["stop"]:
                try:
                    pr.terminate()
                except OSError:
                    pass
            try:
                rc = pr.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pr.kill()
                rc = -9
            cv["proc"] = None
        return rc, ""

    def clam_worker():
        cv = CV
        binp = cv["bin"]
        eng = cv["engine"]
        files = cv["files"]
        total = len(files)
        cv["total"] = total
        cv["errors"] = 0

        if eng == "clamdscan":
            # 先拿 1 个文件探一下：clamd 没起来时，别用 1500+ 批 × 128 个路径去白白撞 73 秒
            probe_lines = []

            def probe_sink(ln):
                clam_feed_infected(ln)
                s2 = (ln or "").strip()
                if s2 and len(probe_lines) < 3:
                    probe_lines.append(s2[:90])

            probe_rc, probe_err = clam_run_proc(
                [binp, "--no-summary", "-i", files[0]], probe_sink)
            fdpass = False
            if probe_rc not in (0, 1):
                # clamd 在跑但读不到文件（权限/作用域存储）时，--fdpass 由 clamdscan 递句柄过去
                probe_rc, probe_err = clam_run_proc(
                    [binp, "--fdpass", "--no-summary", "-i", files[0]],
                    probe_sink)
                fdpass = probe_rc in (0, 1)
            if probe_rc not in (0, 1):
                alt = shutil.which("clamscan")
                if alt and not cv["stop"]:
                    cv["engine"] = "clamscan"
                    cv["bin"] = alt
                    cv["idx"] = 0
                    cv["errors"] = 0
                    cv["cur"] = ""
                    cv["chunk"] = 0
                    cv["batch_n"] = 0
                    cv["fallback"] = True
                    cv["msg"] = ("clamd 没连上 → 自动改用 clamscan（慢）。"
                                 "想快就先起守护进程：Termux 里 `clamd`")
                    return clam_worker()
                cv["state"] = "error"
                cv["diag"] = (probe_lines[0] if probe_lines
                              else (probe_err or ""))[:120]
                cv["msg"] = ("clamd 没连上：先 `clamd`（或 sv start clamd）再扫"
                             "（本机也没有 clamscan 可回退）")
                return

            # 分批进守护进程：每批结束就是一次进度更新，不会「整目录一遍、半天没动静」
            # 批太小 → 进程启动开销吃掉全部时间；批太大 → 进度一卡几分钟。按总数量均摊成 ~150 批
            chunk = max(128, min(512, total // 150))
            cv["chunk"] = chunk
            nb = max(1, (max(0, total - 1) + chunk - 1) // chunk)
            cv["batch_n"] = nb
            cv["idx"] = 1                      # files[0] 已经在探测里扫过
            for bi in range(nb):
                if cv["stop"]:
                    break
                start = 1 + bi * chunk
                batch = files[start:start + chunk]
                if not batch:
                    break
                cv["batch_i"] = bi + 1
                cv["cur"] = batch[0]
                cmd = [binp] + (["--fdpass"] if fdpass else []) + ["--no-summary", "-i"] + batch
                rc, err = clam_run_proc(cmd, clam_feed_infected)
                if rc is None:
                    cv["errors"] += len(batch)
                    cv["msg"] = err
                elif rc not in (0, 1):
                    cv["errors"] += len(batch)   # 该批整体失败（clamd 中途掉了 / 参数不认）
                cv["idx"] = min(total, start + len(batch))
                cv["cur"] = ""
                if cv["stop"]:
                    cv["idx"] = min(total, start)
                    break
            cv["state"] = "stopped" if cv["stop"] else "done"
            cv["cur"] = ""
            if cv["stop"]:
                cv["msg"] = f"已停止（扫完约 {cv['idx']} 个，感染 {len(cv['found'])} 处）"
            elif cv["errors"]:
                cv["msg"] = (f"扫描结束：{cv['errors']} 个失败（clamd 中途断了？"
                             f"感染 {len(cv['found'])} 处）")
            else:
                cv["msg"] = (f"扫描完成：{total} 个文件，"
                             f"感染 {len(cv['found'])} 处")
            return

        # clamscan：单进程 + -v 逐文件输出 → 真的逐文件进度
        import tempfile
        listfile = None
        try:
            fd, listfile = tempfile.mkstemp(prefix="fs_clam_", suffix=".txt")
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                for fp in files:
                    fh.write(fp + "\n")
            cmd = [binp, "-v", "--no-summary", "--file-list", listfile]
            rc, err = clam_run_proc(cmd, clam_feed_line)
        except OSError as e:
            rc, err = None, f"准备文件列表失败：{e}"
        finally:
            if listfile:
                try:
                    os.unlink(listfile)
                except OSError:
                    pass
        if rc is None:
            cv["state"] = "error"
            cv["msg"] = err
            return
        if rc not in (0, 1) and cv["idx"] == 0 and not cv["stop"]:
            # 有些老 clamav 不认 --file-list：退回「一致 320 个一批」的传参方式
            cv["msg"] = "该 clamscan 不支持 --file-list，改用分批传参…"
            for bi in range(0, total, 320):
                if cv["stop"]:
                    break
                batch = files[bi:bi + 320]
                cmd = [binp, "-v", "--no-summary"] + batch
                rc2, _e2 = clam_run_proc(cmd, clam_feed_line)
                if rc2 is None:
                    cv["errors"] += len(batch)
                cv["idx"] = min(total, bi + len(batch))
                if cv["stop"]:
                    break
        cv["state"] = "stopped" if cv["stop"] else "done"
        cv["cur"] = ""
        if cv["stop"]:
            cv["msg"] = f"已停止（已扫 {cv['idx']} 个，感染 {len(cv['found'])} 处）"
        else:
            cv["msg"] = (("（clamd 没连上，已改用 clamscan）" if cv["fallback"] else "")
                         + f"扫描完成：{cv['idx']} / {total} 个文件，"
                         f"感染 {len(cv['found'])} 处"
                         + (f"，{cv['errors']} 个读取失败" if cv["errors"] else ""))

    def clam_prepare():
        """后台展开目录：6271 个文件也不会把界面顶住（原来是在 UI 线程里走的）"""
        cv = CV
        try:
            files, roots, nbytes, trunc = clam_collect(cv["targets"], cv=cv)
        except Exception as e:
            cv["state"] = "error"
            cv["msg"] = f"展开目录失败：{e}"
            return
        cv["files"] = files
        cv["roots"] = roots
        cv["bytes"] = nbytes
        cv["trunc"] = trunc
        cv["total"] = len(files)
        if cv["stop"]:
            cv["state"] = "stopped"
            cv["msg"] = f"已停止（准备阶段，已发现 {len(files)} 个文件）"
            return
        if not files:
            cv["state"] = "error"
            cv["msg"] = "选中的东西里没有文件（只有空目录？）"
            return
        cv["state"] = "running"
        cv["t0"] = time.time()
        cv["_seen"] = None
        threading.Thread(target=clam_worker, daemon=True).start()

    def clam_start():
        CV["stop"] = False
        CV["found"] = []
        CV["idx"] = 0
        CV["cur"] = ""
        CV["errors"] = 0
        CV["files"] = []
        CV["roots"] = []
        CV["total"] = 0
        CV["bytes"] = 0
        CV["walked"] = 0
        CV["chunk"] = 0
        CV["batch_i"] = 0
        CV["batch_n"] = 0
        CV["painted"] = 0.0
        CV["fallback"] = False
        CV["diag"] = ""
        CV["_seen"] = None
        CV["state"] = "prepare"
        CV["msg"] = "正在展开目录…（ESC 可取消）"
        CV["t0"] = time.time()
        threading.Thread(target=clam_prepare, daemon=True).start()

    def clam_open():
        nonlocal mode, dirty
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        CV["targets"] = [e["path"] for e in ents]
        CV["off"] = 0
        CV["trunc"] = False
        CV["engine"] = ("clamdscan" if shutil.which("clamdscan")
                        else ("clamscan" if shutil.which("clamscan") else ""))
        CV["bin"] = shutil.which(CV["engine"]) if CV["engine"] else ""
        CV["cmd"] = ""
        mode = MODE_CLAMSCAN
        dirty = True
        if not CV["engine"]:
            CV["state"] = "error"
            CV["msg"] = ("没找到 clamscan / clamdscan。Termux 上装："
                         "pkg install clamav；再跑 freshclam 拉病毒库")
        else:
            # 展开目录也丢到后台：6000+ 个文件不会再把界面卡住
            clam_start()

    def clam_targets_a_dir():
        """菜单显隐判断：选中项（没选中就看光标项）里有文件夹就返回 True"""
        ents = [original_scan_entries[i] for i in sorted(selected_set)
                if 0 <= i < len(original_scan_entries)
                and not original_scan_entries[i].get("is_parent_link")]
        if not ents and scan_entries:
            cand = scan_entries[min(cursor_idx, len(scan_entries) - 1)]
            if not cand.get("is_parent_link"):
                ents = [cand]
        return any(e.get("is_dir") for e in ents)

    # ---------- 虚拟硬盘（不挂载）：镜像 → 分区 → 用户态文件系统 ----------
    VF = {
        "img": None, "fs": None, "img_path": "", "state": "none",
        "parts": [], "part": None, "part_sel": 0, "label": "",
        "path": (), "entries": [], "sel": 0, "off": 0,
        "msg": "", "note": "",
        "pathbuf": "", "pathcur": 0,
        "namekind": "", "namebuf": "", "namecur": 0, "nametitle": "", "nameraw": "",
        "view": [], "view_off": 0, "view_title": "", "view_bin": False,
        "confirm": ("", 0.0),
        "sector": 512, "probe": {}, "page": 10,
        "arc": "", "arc_kind": "",
        "selected": set(), "clip": {"mode": "", "fs": None, "items": []},
        "menu_sel": 0, "prop": {}, "openbuf": "", "opencur": 0, "openent": None,
        "open_note": "",
    }
    VFA = {
        "active": False, "name": "", "path": (), "tmp": "", "tmpdir": "",
        "size": 0, "duration": 0.0, "pos": 0.0, "playing": False,
        "speed": 1.0, "volume": 100, "mute_prev": 100,
        "tags": {}, "art": b"", "art_cache": {},
        "backend": "", "proc": None, "mpv_sock": "", "mpv_req": 0,
        "base_pos": 0.0, "start_time": 0.0, "last_query": 0.0,
        "note": "", "err": "", "painted": 0.0,
    }
    ART_PAIRS = {}
    ART_BASE = 60

    def vf_path_str(p=None):
        p = VF["path"] if p is None else p
        return "/" + "/".join(p)

    def vf_close(quiet=False):
        nonlocal dirty, mode
        if VFA.get("active"):
            vfa_close(quiet=True, keep_mode=True)
        fs = VF.get("fs")
        img = VF.get("img")
        if fs:
            try:
                fs.flush()
            except Exception:
                pass
            try:
                fs.close()
            except Exception:
                pass
        if img:
            try:
                img.close()
            except Exception:
                pass
        VF.update({"img": None, "fs": None, "img_path": "", "state": "none",
                   "parts": [], "part": None, "path": (), "entries": [],
                   "arc": "", "arc_kind": "",
                   "sel": 0, "off": 0, "confirm": ("", 0.0),
                   "view": [], "view_off": 0,
                   "selected": set(), "clip": {"mode": "", "fs": None, "items": []},
                   "menu_sel": 0, "prop": {}, "openbuf": "", "opencur": 0,
                   "openent": None, "open_note": ""})
        if not quiet:
            set_status("已关闭镜像 / 压缩包（改过的扇区与条目都已落盘）")
            if mode in (MODE_VFS, MODE_VFSNAME, MODE_VFSVIEW, MODE_VFSAUDIO):
                mode = MODE_LIST
        dirty = True

    def vf_refresh(keep_sel=False):
        nonlocal dirty
        fs = VF.get("fs")
        if not fs:
            return False
        old = VF["sel"]
        try:
            VF["entries"] = fs.listdir(VF["path"])
        except VDError as e:
            VF["entries"] = []
            VF["msg"] = str(e)
            dirty = True
            return False
        VF["msg"] = ""
        # 换目录/刷新后索引含义变了，勾选必须清掉，避免误删别的项
        VF["selected"].clear()
        if not keep_sel or old >= len(VF["entries"]):
            VF["sel"] = 0
        else:
            VF["sel"] = old
        VF["off"] = 0
        dirty = True
        return True

    def vf_mount(part):
        nonlocal mode, dirty
        try:
            fs = vd_open_fs(VF["img"], part["lba0"], part["lba1"])
        except VDError as e:
            VF["msg"] = str(e)
            VF["note"] = str(e)
            mode = MODE_VFSPICK
            dirty = True
            return False
        VF["fs"] = fs
        VF["part"] = part
        VF["path"] = ()
        VF["state"] = "mounted"
        VF["msg"] = ""
        VF["part_sel"] = max(0, VF["parts"].index(part)) if part in VF["parts"] else 0
        info = fs.statfs()
        mode = MODE_VFS
        vf_refresh()
        set_status(f"已加载 {os.path.basename(VF['img_path'])} ▸ "
                   f"{info['type']}（{'可写' if info['writable'] else '只读'}）")
        dirty = True
        return True

    def vf_load(path):
        nonlocal mode, dirty
        if VFA.get("active"):
            vfa_close(quiet=True, keep_mode=True)
        path = os.path.expanduser(path.strip().strip('"').strip("'"))
        if path and not os.path.isabs(path):
            path = os.path.join(current_pwd, path)
        path = os.path.normpath(path) if path else ""
        if not path:
            VF["msg"] = "先写镜像路径（可先按 TAB 补全）"
            dirty = True
            return
        if not os.path.exists(path):
            VF["msg"] = f"文件不存在：{path}"
            dirty = True
            return
        if os.path.isdir(path):
            VF["msg"] = "这是个文件夹：给镜像或压缩包文件的路径"
            dirty = True
            return
        ak = arc_kind(path)
        if ak:
            vf_close(quiet=True)
            try:
                fs = open_archive(path)
            except VDError as e:
                VF["msg"] = str(e)
                VF["note"] = str(e)
                dirty = True
                return
            except Exception as e:
                VF["msg"] = f"打开压缩包失败：{e}"[:160]
                VF["note"] = str(e)[:160]
                dirty = True
                return
            VF["fs"] = fs
            VF["img"] = None
            VF["img_path"] = path
            VF["arc"] = ak
            VF["arc_kind"] = ak
            VF["parts"] = []
            VF["part"] = None
            VF["label"] = "压缩包"
            VF["state"] = "mounted"
            VF["path"] = ()
            VF["msg"] = ""
            mode = MODE_VFS
            vf_refresh()
            info3 = fs.statfs()
            set_status(f"已打开 {os.path.basename(path)} ▸ {info3['type']}"
                       f"（{'可写' if info3['writable'] else '只读'}）")
            dirty = True
            return
        vf_close(quiet=True)
        try:
            img = VDImage(path)
            label, parts = vd_read_partitions(img)
        except VDError as e:
            VF["msg"] = str(e)
            VF["note"] = str(e)
            try:
                img.close()
            except Exception:
                pass
            dirty = True
            return
        except Exception as e:
            VF["msg"] = f"加载失败：{e}"[:160]
            try:
                img.close()
            except Exception:
                pass
            dirty = True
            return
        VF["img"] = img
        VF["img_path"] = path
        VF["label"] = label
        VF["parts"] = parts
        VF["probe"] = {}
        for pt in parts:
            try:
                info2 = vd_probe_fs(img, pt["lba0"], pt["lba1"])
            except Exception:
                info2 = None
            VF["probe"][pt["num"]] = info2["tag"] if info2 else "—"
        VF["part_sel"] = 0
        VF["msg"] = ""
        if len(parts) == 1:
            vf_mount(parts[0])
        else:
            VF["state"] = "pick"
            mode = MODE_VFSPICK
            set_status(f"镜像里有 {len(parts)} 个分区，选一个进文件系统")
            dirty = True

    def vf_up():
        nonlocal dirty
        if not VF["path"]:
            VF["msg"] = "已经在根目录：再按 ESC 没地方去了，按 u 卸载"
            dirty = True
            return
        VF["path"] = VF["path"][:-1]
        vf_refresh()
        set_status(f"返回 {vf_path_str()}")

    def vf_enter():
        nonlocal dirty
        ents = VF["entries"]
        if not ents:
            return
        ent = ents[min(VF["sel"], len(ents) - 1)]
        if ent["is_dir"]:
            VF["path"] = VF["path"] + (ent["name"],)
            vf_refresh()
            dirty = True
        else:
            if is_audio_name(ent["name"]):
                vfa_open(ent)
                return
            vf_open_view(ent)

    def vf_open_view(ent):
        nonlocal mode, dirty
        if is_audio_name(ent.get("name", "")):
            vfa_open(ent)
            return
        fs = VF["fs"]
        try:
            data = fs.read_file(VF["path"] + (ent["name"],), max_bytes=2 * 1024 * 1024)
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        VF["view_bin"] = _vfs_looks_binary(data)
        if VF["view_bin"]:
            lines = []
            for off in range(0, min(len(data), 65536), 16):
                chunk = data[off:off + 16]
                hx = " ".join(f"{b:02x}" for b in chunk)
                asc = "".join(chr(b) if 32 <= b < 127 else "." for b in chunk)
                lines.append(f"{off:08X}  {hx:<47}  {asc}")
            if len(data) > 65536:
                lines.append(f"… 只显示前 64 KB（共 {human_size(len(data))}，用 x 导出看全）")
        else:
            text = data.decode("utf-8", "replace")
            lines = text.splitlines() or [""]
            if len(lines) > 6000:
                lines = lines[:6000] + [f"… 只显示前 6000 行（共 {len(lines)} 行，用 x 导出看全）"]
        VF["view"] = lines
        VF["view_off"] = 0
        VF["view_title"] = ent["name"]
        mode = MODE_VFSVIEW
        dirty = True

    def vf_pick_editor():
        ed = os.environ.get("EDITOR") or os.environ.get("VISUAL") or ""
        if ed:
            return ed
        for cand in ("nano", "vim", "vi", "micro", "emacs"):
            if shutil.which(cand):
                return cand
        return ""

    def launch_editor_path(path):
        """把终端交给 $EDITOR 编辑宿主机上的真实文件；返回退出码"""
        nonlocal dirty
        ed = vf_pick_editor()
        if not ed:
            set_status("找不到编辑器：pkg install nano，或设 $EDITOR")
            return -1
        argv = shlex.split(ed) + [path]
        try:
            curses.def_prog_mode()
            curses.endwin()
        except curses.error:
            pass
        rc = 0
        try:
            sys.stdout.write("\x1b[?1006l\x1b[?1000l\x1b[?25h")
            sys.stdout.flush()
            rc = subprocess.call(argv)
        except (OSError, ValueError) as e:
            rc = -1
            print(f"\n编辑器起不来：{e}")
            time.sleep(1.0)
        finally:
            try:
                curses.reset_prog_mode()
                curses.mousemask(curses.ALL_MOUSE_EVENTS)
                sys.stdout.write("\x1b[?1006h")
                sys.stdout.flush()
                curses.curs_set(0)
            except curses.error:
                pass
            stdscr.erase()
            stdscr.refresh()
            dirty = True
        return rc

    def vf_edit(ent):
        nonlocal mode, dirty
        if is_audio_name(ent.get("name", "")):
            vfa_open(ent)
            return
        fs = VF["fs"]
        if ent["is_dir"]:
            VF["msg"] = "文件夹不能这样编辑"
            dirty = True
            return
        if not fs.writable:
            VF["msg"] = fs_ro_text(fs, "编辑")
            dirty = True
            return
        name = ent["name"]
        if ent["size"] > 8 * 1024 * 1024:
            VF["msg"] = f"文件 {human_size(ent['size'])}，太大，先 x 导出再用别的工具改"
            dirty = True
            return
        try:
            data = fs.read_file(VF["path"] + (name,))
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        if _vfs_looks_binary(data):
            VF["msg"] = "看着是二进制文件：先 x 导出，改完再 p 导回（文本编辑器会把它改坏）"
            dirty = True
            return
        ed = vf_pick_editor()
        if not ed:
            VF["msg"] = "找不到编辑器：装 nano（pkg install nano）或设 $EDITOR"
            dirty = True
            return
        tmpdir = os.environ.get("TMPDIR") or "/tmp"
        try:
            fd, tmp = tempfile.mkstemp(prefix="vfs_", suffix=".txt", dir=tmpdir)
            with os.fdopen(fd, "wb") as f:
                f.write(data)
        except OSError as e:
            VF["msg"] = f"写临时文件失败：{e}"
            dirty = True
            return
        argv = shlex.split(ed) + [tmp]
        try:
            curses.def_prog_mode()
            curses.endwin()
        except curses.error:
            pass
        try:
            sys.stdout.write("\x1b[?1006l\x1b[?1000l\x1b[?25h")
            sys.stdout.flush()
            rc = subprocess.call(argv)
        except (OSError, ValueError) as e:
            rc = -1
            print(f"\n编辑器起不来：{e}")
            time.sleep(1.0)
        finally:
            try:
                curses.reset_prog_mode()
                curses.mousemask(curses.ALL_MOUSE_EVENTS)
                sys.stdout.write("\x1b[?1006h")
                sys.stdout.flush()
                curses.curs_set(0)
            except curses.error:
                pass
            stdscr.erase()
            stdscr.refresh()
            dirty = True
        try:
            with open(tmp, "rb") as f:
                new = f.read()
        finally:
            try:
                os.unlink(tmp)
            except OSError:
                pass
        if rc != 0:
            VF["msg"] = f"编辑器退出码 {rc}，这次没写回"
            dirty = True
            return
        if new == data:
            VF["msg"] = "内容没变，镜子里的文件保持原样"
            dirty = True
            return
        try:
            fs.write_file(VF["path"] + (name,), new)
        except VDError as e:
            VF["msg"] = f"写回失败：{e}"
            dirty = True
            return
        vf_refresh(keep_sel=True)
        set_status(f"已写回镜像：{name}（{human_size(len(new))}，"
                   f"{'+' if len(new) >= len(data) else ''}{len(new) - len(data)} 字节）")
        dirty = True

    def vf_export(ent):
        nonlocal dirty
        fs = VF["fs"]
        try:
            data = fs.read_file(VF["path"] + (ent["name"],))
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        base = ent["name"]
        try:
            dst = unique_target(current_pwd, base)
        except Exception:
            dst = os.path.join(current_pwd, base)
        try:
            with open(dst, "wb") as f:
                f.write(data)
        except OSError as e:
            VF["msg"] = f"导出失败：{e}"
            dirty = True
            return
        set_status(f"已导出到 {dst}（{human_size(len(data))}）")
        dirty = True

    def vf_import(src):
        nonlocal dirty
        src = os.path.expanduser(src.strip().strip('"').strip("'"))
        fs = VF["fs"]
        if not src or not os.path.exists(src):
            VF["msg"] = f"本机文件不存在：{src or '(空)'}"
            dirty = True
            return
        if os.path.isdir(src):
            VF["msg"] = "导进来只能是文件，文件夹先打包"
            dirty = True
            return
        if not getattr(fs, "can_create", True):
            VF["msg"] = fs_edit_only_text(fs)
            dirty = True
            return
        base = os.path.basename(src.rstrip("/"))
        try:
            with open(src, "rb") as f:
                data = f.read()
        except OSError as e:
            VF["msg"] = f"读本机文件失败：{e}"
            dirty = True
            return
        try:
            fs.write_file(VF["path"] + (base,), data)
        except VDError as e:
            VF["msg"] = f"写入镜像失败：{e}"
            dirty = True
            return
        vf_refresh(keep_sel=True)
        vf_select_name(base)
        set_status(f"已从本机导入 {base}（{human_size(len(data))}）")
        dirty = True

    def vf_name_start(kind, title, prefill=""):
        nonlocal mode, dirty
        fsv = VF.get("fs")
        if kind in ("file", "dir", "rename") and fsv is not None:
            if not fsv.writable:
                VF["msg"] = fs_ro_text(fsv, {"file": "新建文件", "dir": "新建文件夹", "rename": "改名"}[kind])
                dirty = True
                return
            if not getattr(fsv, "can_create", True):
                VF["msg"] = fs_edit_only_text(fsv)
                dirty = True
                return
        VF["namekind"] = kind
        VF["nametitle"] = title
        VF["namebuf"] = prefill
        VF["namecur"] = len(prefill)
        mode = MODE_VFSNAME
        dirty = True

    def vf_name_apply():
        nonlocal mode, dirty
        fs = VF["fs"]
        raw = VF["namebuf"].strip()
        kind = VF["namekind"]
        if kind == "import":
            mode = MODE_VFS
            vf_import(raw)
            return
        name = raw.strip().strip("/")
        if not name:
            VF["msg"] = "名字不能空"
            dirty = True
            return
        if name in (".", "..") or "/" in name or "\\" in name:
            VF["msg"] = "名字只能一段，不能带 / 或 .."
            dirty = True
            return
        try:
            if kind == "file":
                fs.write_file(VF["path"] + (name,), b"")
            elif kind == "dir":
                fs.mkdir(VF["path"] + (name,))
            elif kind == "rename":
                fs.rename(VF["path"] + (VF["nameraw"],), name)
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        VF["msg"] = ""
        mode = MODE_VFS
        vf_refresh(keep_sel=True)
        vf_select_name(name)
        if kind == "file":
            set_status(f"已新建空文件 {name}（按 e 编辑）")
        elif kind == "dir":
            set_status(f"已新建文件夹 {name}")
        else:
            set_status(f"已改名 → {name}")
        dirty = True

    def vf_find_entry(name):
        for e in VF["entries"]:
            if e["name"] == name:
                return e
        return None

    def _vf_unique_name(base, ext=""):
        names = {e["name"].casefold() for e in VF["entries"]}
        cand = base + ext
        i = 2
        while cand.casefold() in names:
            cand = f"{base} ({i}){ext}"
            i += 1
        return cand

    def vf_new_text():
        nonlocal dirty
        fs = VF["fs"]
        if not fs.writable:
            VF["msg"] = fs_ro_text(fs, "新建文件")
            dirty = True
            return
        if not getattr(fs, "can_create", True):
            VF["msg"] = fs_edit_only_text(fs)
            dirty = True
            return
        name = _vf_unique_name("新建文本文档", ".txt")
        try:
            fs.write_file(VF["path"] + (name,), b"")
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        vf_refresh(keep_sel=True)
        vf_select_name(name)
        ent = vf_find_entry(name)
        if ent:
            set_status(f"已建 {name}，进编辑器写内容")
            vf_edit(ent)
        else:
            set_status(f"已建 {name}")
        dirty = True

    def vf_new_brief():
        nonlocal dirty
        fs = VF["fs"]
        if not fs.writable:
            VF["msg"] = fs_ro_text(fs, "新建公文包")
            dirty = True
            return
        if not getattr(fs, "can_create", True):
            VF["msg"] = fs_edit_only_text(fs)
            dirty = True
            return
        name = _vf_unique_name("新建公文包")
        d = VF["path"] + (name,)
        try:
            fs.mkdir(d)
            fs.write_file(d + ("desktop.ini",), briefcase_desktop_ini())
            fs.write_file(d + ("Briefcase Database",), briefcase_db())
            try:
                fs.set_attr(d + ("desktop.ini",), 0x06)
                fs.set_attr(d + ("Briefcase Database",), 0x06)
                fs.set_attr(d, 0x11)
            except (VDError, AttributeError):
                pass
        except VDError as e:
            VF["msg"] = f"建公文包失败：{e}"
            dirty = True
            return
        vf_refresh(keep_sel=True)
        vf_select_name(name)
        set_status(f"已建公文包 {name}（desktop.ini CLSID + Briefcase Database，H/S 已打）")
        dirty = True

    def vf_new_vcf():
        nonlocal dirty
        fs = VF["fs"]
        if not fs.writable:
            VF["msg"] = fs_ro_text(fs, "新建名片")
            dirty = True
            return
        if not getattr(fs, "can_create", True):
            VF["msg"] = fs_edit_only_text(fs)
            dirty = True
            return
        name = _vf_unique_name("新建联系人", ".vcf")
        try:
            fs.write_file(VF["path"] + (name,), vcard_text())
        except VDError as e:
            VF["msg"] = str(e)
            dirty = True
            return
        vf_refresh(keep_sel=True)
        vf_select_name(name)
        ent = vf_find_entry(name)
        if ent:
            set_status(f"已建 {name}，进编辑器填 FN / TEL / EMAIL")
            vf_edit(ent)
        else:
            set_status(f"已建 {name}")
        dirty = True

    def vf_delete(ent):
        nonlocal dirty
        fs = VF["fs"]
        if not fs.writable:
            VF["msg"] = fs_ro_text(fs, "删除")
            dirty = True
            return
        if not getattr(fs, "can_create", True):
            VF["msg"] = fs_edit_only_text(fs)
            dirty = True
            return
        target = VF["path"] + (ent["name"],)
        key = "/".join(target)
        last_key, last_t = VF["confirm"]
        if last_key == key and time.time() - last_t < 4.0:
            VF["confirm"] = ("", 0.0)
            try:
                fs.delete(target)
            except VDError as e:
                VF["msg"] = f"删除失败：{e}"
                dirty = True
                return
            vf_refresh(keep_sel=True)
            set_status(f"已删除 {ent['name']}（簇链已回收）")
            dirty = True
            return
        VF["confirm"] = (key, time.time())
        VF["msg"] = f"再按一次 d 确认删除 {ent['name']}（4 秒内有效）"
        dirty = True

    def vf_target_indices():
        idxs = sorted(i for i in VF.get("selected", set())
                      if 0 <= i < len(VF["entries"]))
        if not idxs and VF["entries"]:
            idxs = [min(VF["sel"], len(VF["entries"]) - 1)]
        return idxs

    def vf_select_all():
        VF["selected"] = {i for i, e in enumerate(VF["entries"])}
        VF["msg"] = f"已全选 {len(VF['selected'])} 项"
        dirty = True

    def vf_clipboard(mode):
        nonlocal dirty
        fs = VF.get("fs")
        if not fs or not VF["entries"]:
            VF["msg"] = "当前目录没有可选中的条目"
            dirty = True
            return
        if mode == "cut" and not getattr(fs, "writable", False):
            VF["msg"] = fs_ro_text(fs, "剪切")
            dirty = True
            return
        idxs = vf_target_indices()
        items = []
        for i in idxs:
            e = VF["entries"][i]
            items.append({"path": VF["path"] + (e["name"],),
                          "name": e["name"], "is_dir": e["is_dir"]})
        VF["clip"] = {"mode": mode, "fs": fs, "items": items}
        names = ", ".join(x["name"] for x in items[:3])
        if len(items) > 3:
            names += f" …(+{len(items) - 3})"
        set_status(f"📋 已{'复制' if mode == 'copy' else '剪切'} {len(items)} 项: {names}")
        VF["msg"] = ""
        dirty = True

    def vf_unique_in(parent, name, is_dir):
        names = {e["name"].casefold() for e in VF["fs"].listdir(parent)}
        if name.casefold() not in names:
            return name
        stem, dot, ext = name.rpartition(".")
        if is_dir or not dot:
            stem, ext = name, ""
        i = 2
        while True:
            cand = f"{stem} ({i}){('.' + ext) if ext else ''}"
            if cand.casefold() not in names:
                return cand
            i += 1

    def vf_copy_tree(src, dst, errors):
        fs = VF["fs"]
        try:
            fs.mkdir(dst)
        except VDError as e:
            errors.append(f"{'/'.join(dst)}: {e}")
            return
        try:
            kids = fs.listdir(src)
        except VDError as e:
            errors.append(f"{'/'.join(src)}: {e}")
            return
        for e in kids:
            cp = src + (e["name"],)
            dp = dst + (e["name"],)
            if e["is_dir"]:
                vf_copy_tree(cp, dp, errors)
            else:
                try:
                    data = fs.read_file(cp)
                    fs.write_file(dp, data)
                    try:
                        fs.set_attr(dp, e.get("attr") or 0)
                    except Exception:
                        pass
                except VDError as ex:
                    errors.append(f"{'/'.join(cp)}: {ex}")

    def vf_rm_tree(path, ent):
        fs = VF["fs"]
        if ent["is_dir"]:
            for e in fs.listdir(path):
                vf_rm_tree(path + (e["name"],), e)
        fs.delete(path)

    def vf_paste():
        nonlocal dirty
        fs = VF.get("fs")
        clip = VF.get("clip") or {}
        items = clip.get("items") or []
        if not fs:
            VF["msg"] = "没有挂载文件系统"
            dirty = True
            return
        if not items:
            VF["msg"] = "剪贴板为空：先用菜单里的复制或剪切"
            dirty = True
            return
        if clip.get("fs") is not fs:
            VF["msg"] = "剪贴板来自另一个镜像/压缩包；重开同一个包再粘"
            dirty = True
            return
        if not getattr(fs, "writable", False):
            VF["msg"] = fs_ro_text(fs, "粘贴")
            dirty = True
            return
        errors = []
        dest = VF["path"]
        for it in items:
            src = tuple(it["path"])
            base = it["name"]
            name = vf_unique_in(dest, base, it["is_dir"])
            dp = dest + (name,)
            if it["is_dir"] and ("/".join(dest) + "/").startswith("/".join(src) + "/"):
                errors.append(f"{base}: 不能粘到自身或子目录")
                continue
            before = len(errors)
            try:
                if it["is_dir"]:
                    vf_copy_tree(src, dp, errors)
                else:
                    data = fs.read_file(src)
                    fs.write_file(dp, data)
                if clip.get("mode") == "cut" and len(errors) == before:
                    vf_rm_tree(src, it)
            except VDError as e:
                errors.append(f"{base}: {e}")
        vf_refresh(keep_sel=False)
        VF["selected"].clear()
        if clip.get("mode") == "cut" and not errors:
            VF["clip"] = {"mode": "", "fs": None, "items": []}
        set_status(f"粘贴完成：{len(items)} 项" + (f"，{len(errors)} 项失败" if errors else ""))
        if errors:
            VF["msg"] = "；".join(errors[:3])
        dirty = True

    def vf_shred_tree(path, ent, errors):
        fs = VF["fs"]
        if ent["is_dir"]:
            for e in fs.listdir(path):
                vf_shred_tree(path + (e["name"],), e, errors)
        else:
            try:
                data = fs.read_file(path)
                if len(data) <= 32 * 1024 * 1024:
                    fs.write_file(path, b"\x00" * len(data))
            except VDError as e:
                errors.append(f"{ent['name']}: 覆写失败 {e}")
        try:
            fs.delete(path)
        except VDError as e:
            errors.append(f"{ent['name']}: 删除失败 {e}")

    def vf_shred_selected():
        nonlocal dirty
        fs = VF.get("fs")
        if not fs or not VF["entries"]:
            VF["msg"] = "当前目录没有可粉碎的条目"
            dirty = True
            return
        if not getattr(fs, "writable", False):
            VF["msg"] = fs_ro_text(fs, "粉碎删除")
            dirty = True
            return
        idxs = vf_target_indices()
        targets = [VF["entries"][i] for i in idxs]
        key = "shred:" + "|".join("/".join(VF["path"] + (e["name"],))
                                   for e in targets)
        last_key, last_t = VF.get("confirm", ("", 0.0))
        if last_key != key or time.time() - last_t >= 5.0:
            VF["confirm"] = (key, time.time())
            VF["msg"] = f"再执行一次「粉碎删除」确认 {len(targets)} 项（5 秒内有效）"
            dirty = True
            return
        VF["confirm"] = ("", 0.0)
        errors = []
        for e in targets:
            try:
                vf_shred_tree(VF["path"] + (e["name"],), e, errors)
            except VDError as ex:
                errors.append(f"{e['name']}: {ex}")
        vf_refresh(keep_sel=False)
        VF["selected"].clear()
        set_status(f"已粉碎删除 {len(targets)} 项" + (f"，{len(errors)} 项失败" if errors else ""))
        if errors:
            VF["msg"] = "；".join(errors[:3])
        dirty = True

    def vf_select_name(name):
        for i, e in enumerate(VF["entries"]):
            if e["name"] == name:
                VF["sel"] = i
                break

    def _vfs_looks_binary(data):
        chunk = data[:4096]
        if not chunk:
            return False
        if b"\x00" in chunk:
            return True
        bad = sum(1 for b in chunk if b < 9 or 13 < b < 32)
        return bad / len(chunk) > 0.05

    def vf_show_info():
        nonlocal dirty
        fs = VF.get("fs")
        if not fs:
            return
        info = fs.statfs()
        if VF.get("arc"):
            VF["msg"] = (f"{info['type']} · {info.get('files', 0)} 个文件 · 解压后 "
                         f"{human_size(info['total'])} · "
                         f"{'可写（改完自动重写整个包）' if info['writable'] else '只读'}")
            dirty = True
            return
        free = "未知" if info["free"] < 0 else human_size(info["free"])
        VF["msg"] = (f"{info['type']} · 卷标 {info['label']} · 簇 {human_size(info['cluster'])}"
                     f" · 总 {human_size(info['total'])} · 空闲 {free}"
                     f" · {'可写' if info['writable'] else '只读'}")
        dirty = True

    def vf_props_open():
        nonlocal mode, dirty
        fs = VF.get("fs")
        if not fs or not VF["entries"]:
            VF["msg"] = "当前目录没有可查看属性的条目"
            dirty = True
            return
        idxs = vf_target_indices()
        e = VF["entries"][idxs[0]]
        writable = bool(getattr(fs, "writable", False))
        attr_ok = bool(getattr(fs, "set_attr", None)
                       and writable and getattr(fs, "attr_writable", True))
        VF["prop"] = {"path": VF["path"] + (e["name"],), "name": e["name"],
                      "is_dir": e["is_dir"], "attr": e.get("attr") or 0,
                      "size": e.get("size") or 0,
                      "mtime": e.get("mtime") or 0,
                      "can": attr_ok,
                      "note": "" if attr_ok else
                              ("NTFS 属性写入暂不支持（只能读/改名/覆盖已有文件）"
                               if not attr_ok and writable else "只读文件系统，不能改属性")}
        VF["msg"] = ""
        mode = MODE_VFSPROPS
        dirty = True

    def vf_props_toggle(bit):
        p = VF.get("prop") or {}
        if not p.get("can"):
            p["note"] = "只读显示：当前文件系统不能改属性"
            return
        p["attr"] = int(p.get("attr") or 0) ^ int(bit)

    def vf_props_apply():
        nonlocal mode, dirty
        fs = VF.get("fs")
        p = VF.get("prop") or {}
        if not fs or not p:
            mode = MODE_VFS
            return
        if not p.get("can"):
            VF["msg"] = p.get("note") or "当前文件系统不能改属性"
            mode = MODE_VFS
            dirty = True
            return
        attr = int(p.get("attr") or 0)
        if p.get("is_dir"):
            attr |= 0x10
        try:
            fs.set_attr(tuple(p["path"]), attr)
        except (VDError, AttributeError) as e:
            VF["msg"] = f"属性写入失败：{e}"
            mode = MODE_VFS
            dirty = True
            return
        mode = MODE_VFS
        vf_refresh(keep_sel=True)
        vf_select_name(p["name"])
        set_status(f"属性已保存：{p['name']}  attr=0x{attr:02X}")
        dirty = True

    def vf_openwith_start(ent):
        nonlocal mode, dirty
        fs = VF.get("fs")
        if not fs:
            return
        if ent["is_dir"]:
            VF["msg"] = "文件夹不能直接这样打开；进目录后选里面的文件，或先导出整个目录"
            dirty = True
            return
        VF["openent"] = {"path": VF["path"] + (ent["name"],), "name": ent["name"],
                         "size": ent.get("size") or 0,
                         "writable": bool(getattr(fs, "writable", False))}
        VF["openbuf"] = vf_pick_editor() or ""
        VF["opencur"] = len(VF["openbuf"])
        VF["open_note"] = ("程序命令；{file} 会替换成临时解压出来的文件。"
                           "留空=默认编辑器。程序退出后若文件变了，自动写回镜像/压缩包。")
        mode = MODE_VFSOPEN
        dirty = True

    def vf_openwith_apply():
        nonlocal mode, dirty
        fs = VF.get("fs")
        ent = VF.get("openent") or {}
        if not fs or not ent:
            mode = MODE_VFS
            return
        cmd = VF.get("openbuf", "").strip()
        if not cmd:
            cmd = vf_pick_editor()
        if not cmd:
            VF["msg"] = "没有程序：先装 nano / 设 $EDITOR，或在框里写程序命令"
            dirty = True
            return
        try:
            argv0 = shlex.split(cmd)
        except ValueError as e:
            VF["msg"] = f"命令解析失败：{e}"
            dirty = True
            return
        if not argv0:
            VF["msg"] = "命令是空的"
            dirty = True
            return
        binp = argv0[0]
        if os.path.sep in binp:
            if not os.path.exists(binp):
                VF["msg"] = f"程序不存在：{binp}"
                dirty = True
                return
        elif not shutil.which(binp):
            VF["msg"] = f"PATH 里找不到：{binp}"
            dirty = True
            return
        try:
            data = fs.read_file(tuple(ent["path"]))
        except VDError as e:
            VF["msg"] = f"读取失败：{e}"
            dirty = True
            return
        tmpdir = tempfile.mkdtemp(prefix="vfsopen_")
        name = os.path.basename(str(ent.get("name") or "file")) or "file"
        tmp = os.path.join(tmpdir, name)
        new = data
        rc = 0
        try:
            with open(tmp, "wb") as f:
                f.write(data)
            args = [a.replace("{}", tmp).replace("{file}", tmp) for a in argv0]
            if not any(("{file}" in a or "{}" in a) for a in argv0[1:]):
                args.append(tmp)
            try:
                curses.def_prog_mode()
                curses.endwin()
            except curses.error:
                pass
            try:
                sys.stdout.write("\x1b[?1006l\x1b[?1000l\x1b[?25h")
                sys.stdout.flush()
                rc = subprocess.call(args, cwd=tmpdir)
            except (OSError, ValueError) as e:
                rc = -1
                print(f"\n程序起不来：{e}")
                time.sleep(1.0)
            try:
                curses.reset_prog_mode()
                curses.mousemask(curses.ALL_MOUSE_EVENTS)
                sys.stdout.write("\x1b[?1006h")
                sys.stdout.flush()
                curses.curs_set(0)
            except curses.error:
                pass
            stdscr.erase()
            stdscr.refresh()
            with open(tmp, "rb") as f:
                new = f.read()
        finally:
            try:
                shutil.rmtree(tmpdir, ignore_errors=True)
            except Exception:
                pass
            mode = MODE_VFS
            dirty = True
        if rc != 0:
            VF["msg"] = f"程序退出码 {rc}；只写回已保存到临时文件的内容"
            dirty = True
        if new == data:
            set_status(f"程序退出，文件没有变化：{name}")
            dirty = True
            return
        if not ent.get("writable"):
            VF["msg"] = f"程序改了临时文件，但当前镜像/压缩包只读，没写回（{human_size(len(new))}）"
            dirty = True
            return
        try:
            fs.write_file(tuple(ent["path"]), new)
        except VDError as e:
            VF["msg"] = f"写回失败：{e}"
            dirty = True
            return
        vf_refresh(keep_sel=True)

    def fmt_audio_dur(sec):
        try:
            sec = max(0, int(float(sec)))
        except Exception:
            sec = 0
        hh, mm, ss = sec // 3600, (sec % 3600) // 60, sec % 60
        return f"{hh}:{mm:02d}:{ss:02d}" if hh else f"{mm:02d}:{ss:02d}"

    def vfa_color_idx(rgb):
        r, g, b = rgb
        if curses.COLORS >= 256:
            return 16 + 36 * max(0, min(5, int(r // 51))) \
                + 6 * max(0, min(5, int(g // 51))) + max(0, min(5, int(b // 51)))
        lum = (r + g + b) // 3
        if lum < 32: return curses.COLOR_BLACK
        if lum < 96: return curses.COLOR_BLUE if b > r else curses.COLOR_RED
        if lum < 160: return curses.COLOR_GREEN if g > r else curses.COLOR_MAGENTA
        if lum < 224: return curses.COLOR_YELLOW if r > b else curses.COLOR_CYAN
        return curses.COLOR_WHITE

    def vfa_art_attr(top, bottom):
        if not curses.has_colors() or curses.COLORS <= 0:
            return curses.A_DIM
        key = (vfa_color_idx(top), vfa_color_idx(bottom))
        pair = ART_PAIRS.get(key)
        if pair is not None:
            return curses.color_pair(pair)
        maxp = curses.COLOR_PAIRS - 1
        if ART_BASE >= maxp:
            return curses.A_DIM
        cap = maxp - ART_BASE
        if len(ART_PAIRS) >= cap:
            pair = ART_BASE + 1
        else:
            pair = ART_BASE + len(ART_PAIRS) + 1
        try:
            curses.init_pair(pair, key[0], key[1])
            ART_PAIRS[key] = pair
        except curses.error:
            return curses.A_DIM
        return curses.color_pair(pair)

    def vfa_button_boxes(h, w):
        a = VFA
        labels = [("||" if a.get("playing") else "▶", "play")]
        sp = float(a.get("speed") or 1.0)
        labels.append((f"{sp:g}x", "speed"))
        labels += [("Vol-", "vol-"), ("Vol+", "vol+"), ("Close", "close")]
        x = 1
        out = []
        for lab, act in labels:
            txt = f"[{lab}]"
            if x + len(txt) >= w:
                break
            out.append((x, x + len(txt) - 1, act, txt))
            x += len(txt) + 1
        return out

    def vfa_progress_geo(h, w):
        left = fmt_audio_dur(VFA.get("pos", 0))
        right = fmt_audio_dur(VFA.get("duration", 0))
        y = max(0, h - 2)
        bx = len(left) + 2
        bw = max(6, min(w - bx - len(right) - 3, 72))
        return y, bx, bw, left, right

    def vfa_volume_geo(h, w):
        lab = f"Vol {int(VFA.get('volume', 0))}% ["
        y = max(0, h - 3)
        bx = len(lab)
        bw = max(4, min(w - bx - 3, 30))
        return y, bx, bw, lab

    def vfa_draw():
        a = VFA
        h, w = stdscr.getmaxyx()
        put(0, 0, f"🎵  TUI 音乐播放器 · {clip(a.get('name', ''), max(10, w - 28))}   {VERSION}",
            curses.A_BOLD, maxcols=w - 1)
        put(1, 0, "-" * (w - 1), curses.A_DIM)
        art_cols = min(30, max(10, w // 3))
        art_rows = max(3, min(max(3, h - 10), 18))
        ax, ay = 1, 3
        if a.get("art"):
            key = (art_cols, art_rows)
            cells = a.get("art_cache", {}).get(key)
            if cells is None:
                cells = album_art_cells(a.get("art") or b"", art_cols, art_rows)
                a.setdefault("art_cache", {})[key] = cells
            if cells:
                for yy in range(art_rows):
                    for xx in range(art_cols):
                        c, top, bottom = cells[yy * art_cols + xx]
                        put(ay + yy, ax + xx, c, vfa_art_attr(top, bottom))
            else:
                for yy in range(art_rows):
                    put(ay + yy, ax, clip("░" * art_cols, art_cols), curses.A_DIM)
        else:
            for yy in range(art_rows):
                put(ay + yy, ax, clip("░" * art_cols, art_cols),
                    curses.A_DIM if yy != art_rows // 2 else curses.A_BOLD)
            put(ay + art_rows // 2, ax + max(0, art_cols // 2 - 1), "♪", curses.A_BOLD)
        tags = a.get("tags") or {}
        tx = art_cols + 3
        tw = max(8, w - tx - 1)
        lines = [
            ("标题", tags.get("title") or "—"),
            ("歌手", tags.get("artist") or "—"),
            ("专辑", tags.get("album") or "—"),
            ("年份", tags.get("year") or "—"),
            ("流派", tags.get("genre") or "—"),
            ("格式", f"{tags.get('format') or 'AUDIO'}  ·  {fmt_audio_dur(a.get('duration', 0))}"
                     f"  ·  {human_size(a.get('size', 0))}"),
        ]
        for i, (k, v) in enumerate(lines):
            put(ay + i, tx, clip(f"{k}: {v}", tw), curses.A_BOLD if i == 0 else curses.A_NORMAL,
                maxcols=tw)
        put(ay + len(lines) + 1, tx,
            clip("ID3: " + (tags.get("tagkind") or "未发现标签"), tw),
            curses.A_DIM, maxcols=tw)
        if a.get("note"):
            put(max(0, h - 5), 0, clip("ℹ " + str(a["note"]), w - 1),
                curses.A_DIM, maxcols=w - 1)
        if a.get("err"):
            put(max(0, h - 5), 0, clip("⚠ " + str(a["err"]), w - 1),
                curses.A_REVERSE, maxcols=w - 1)
        # 进度条：横线 + 当前位置方块
        y, bx, bw, left, right = vfa_progress_geo(h, w)
        pos = max(0.0, float(a.get("pos", 0)))
        dur = max(0.0, float(a.get("duration", 0)))
        ratio = (pos / dur) if dur > 0 else 0.0
        ratio = max(0.0, min(1.0, ratio))
        cells = int(round(ratio * max(0, bw - 1)))
        bar = "─" * max(0, bw)
        if bar:
            bar = bar[:cells] + "█" + bar[cells + 1:]
        put(y, 0, f"{left} [", curses.A_BOLD, maxcols=w - 1)
        put(y, bx, bar, curses.A_BOLD | curses.A_REVERSE, maxcols=bw)
        put(y, bx + bw, f"] {right}", curses.A_BOLD, maxcols=max(1, w - bx - bw))
        # 音量条
        vy, vx, vw, lab = vfa_volume_geo(h, w)
        vv = int(max(0, min(100, a.get("volume", 0))))
        vcells = int(round(vv / 100 * max(0, vw - 1)))
        vbar = "─" * max(0, vw)
        if vbar:
            vbar = vbar[:vcells] + "█" + vbar[vcells + 1:]
        put(vy, 0, lab, curses.A_DIM, maxcols=w - 1)
        put(vy, vx, vbar, curses.A_DIM | curses.A_REVERSE, maxcols=vw)
        put(vy, vx + vw, "]", curses.A_DIM, maxcols=1)
        put(max(0, h - 4), 0,
            "空格/ENTER 播放暂停  ←→ 快退快进  ↑↓ 音量  S 倍速  M 静音  ESC 关闭",
            curses.A_DIM, maxcols=w - 1)
        for x1, x2, act, txt in vfa_button_boxes(h, w):
            put(h - 1, x1, txt, curses.A_BOLD | curses.A_REVERSE, maxcols=len(txt))

    def vfa_mpv_cmd(cmd):
        a = VFA
        sk = a.get("mpv_sock")
        if not sk:
            return None
        s = None
        try:
            s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            s.settimeout(0.35)
            s.connect(sk)
            a["mpv_req"] = int(a.get("mpv_req", 0)) + 1
            rid = a["mpv_req"]
            req = {"command": cmd, "request_id": rid}
            s.sendall((json.dumps(req) + "\n").encode("utf-8"))
            deadline = time.monotonic() + 0.45
            buf = b""
            while time.monotonic() < deadline:
                chunk = s.recv(4096)
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    if not line.strip():
                        continue
                    try:
                        obj = json.loads(line.decode("utf-8", "replace"))
                    except Exception:
                        continue
                    if obj.get("request_id") == rid:
                        if obj.get("error") == "success":
                            return obj.get("data", True)
                        return None
        except Exception:
            return None
        finally:
            if s:
                try:
                    s.close()
                except Exception:
                    pass
        return None

    def vfa_stop_proc():
        a = VFA
        proc = a.get("proc")
        if proc:
            try:
                if a.get("backend") == "mpv":
                    vfa_mpv_cmd(["quit"])
                else:
                    try:
                        proc.send_signal(signal.SIGCONT)
                    except Exception:
                        pass
                    proc.terminate()
            except Exception:
                pass
            try:
                proc.wait(timeout=0.8)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            try:
                proc.wait(timeout=0.4)
            except Exception:
                pass
        a["proc"] = None
        a["mpv_sock"] = ""

    def vfa_start_mpv(pos):
        a = VFA
        tmp = a.get("tmp") or ""
        if not tmp or not shutil.which("mpv"):
            return False
        sock = os.path.join(a.get("tmpdir") or os.path.dirname(tmp),
                            "mpv_" + secrets.token_hex(4) + ".sock")
        args = ["mpv", "--no-video", "--audio-display=no", "--force-window=no",
                "--really-quiet", "--no-terminal", "--idle=yes",
                "--input-ipc-server=" + sock,
                "--volume=" + str(int(a.get("volume", 100))),
                "--speed=" + str(float(a.get("speed", 1.0))),
                "--start=" + f"{max(0.0, float(pos)):.3f}", tmp]
        try:
            proc = subprocess.Popen(args, stdin=subprocess.DEVNULL,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                    cwd=a.get("tmpdir") or None)
        except Exception:
            return False
        deadline = time.monotonic() + 1.4
        while time.monotonic() < deadline:
            if os.path.exists(sock):
                break
            if proc.poll() is not None:
                break
            time.sleep(0.035)
        if not os.path.exists(sock):
            try:
                proc.terminate()
            except Exception:
                pass
            return False
        a["proc"] = proc
        a["mpv_sock"] = sock
        a["base_pos"] = float(pos)
        a["start_time"] = time.monotonic()
        if not a.get("playing"):
            vfa_mpv_cmd(["set_property", "pause", True])
        return True

    def vfa_start_ffplay(pos):
        a = VFA
        tmp = a.get("tmp") or ""
        if not tmp or not shutil.which("ffplay"):
            return False
        args = ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet",
                "-volume", str(int(a.get("volume", 100)))]
        if pos > 0:
            args += ["-ss", f"{float(pos):.3f}"]
        if abs(float(a.get("speed", 1.0)) - 1.0) > 0.01:
            args += ["-af", f"atempo={float(a['speed']):g}"]
        args.append(tmp)
        try:
            proc = subprocess.Popen(args, stdin=subprocess.DEVNULL,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                    cwd=a.get("tmpdir") or None)
        except Exception:
            return False
        a["proc"] = proc
        a["base_pos"] = float(pos)
        a["start_time"] = time.monotonic()
        if not a.get("playing"):
            try:
                proc.send_signal(signal.SIGSTOP)
            except Exception:
                pass
        return True

    def vfa_start_backend():
        a = VFA
        vfa_stop_proc()
        dur = max(0.0, float(a.get("duration") or 0))
        pos = max(0.0, float(a.get("pos") or 0))
        if dur:
            pos = min(pos, dur)
        if a.get("backend") == "mpv":
            if vfa_start_mpv(pos):
                return True
            a["note"] = "mpv 起不来，换 ffplay"
            a["backend"] = "ffplay" if shutil.which("ffplay") else "silent"
        if a.get("backend") == "ffplay":
            if vfa_start_ffplay(pos):
                return True
            a["note"] = "ffplay 起不来，转无声演示"
            a["backend"] = "silent"
        a["base_pos"] = pos
        a["start_time"] = time.monotonic()
        a["proc"] = None
        a["note"] = a.get("note") or "没找到 mpv/ffplay：界面和进度是演示模式（无声）"
        return True

    def vfa_tick():
        a = VFA
        if not a.get("active"):
            return False
        changed = False
        now = time.monotonic()
        proc = a.get("proc")
        if a.get("backend") == "mpv":
            if proc is not None and proc.poll() is not None:
                if a.get("playing"):
                    a["playing"] = False
                    if a.get("duration"):
                        a["pos"] = float(a["duration"])
                    changed = True
            if proc is not None and proc.poll() is None and now - float(a.get("last_query", 0)) >= 0.2:
                a["last_query"] = now
                p = vfa_mpv_cmd(["get_property", "time-pos"])
                if isinstance(p, (int, float)):
                    a["pos"] = max(0.0, float(p)); changed = True
                d = vfa_mpv_cmd(["get_property", "duration"])
                if isinstance(d, (int, float)) and d > 0:
                    a["duration"] = float(d)
                pq = vfa_mpv_cmd(["get_property", "pause"])
                if isinstance(pq, bool):
                    a["playing"] = not pq
                eof = vfa_mpv_cmd(["get_property", "eof-reached"])
                if eof is True:
                    a["playing"] = False
                    if a.get("duration"):
                        a["pos"] = float(a["duration"])
                    changed = True
        else:
            if proc is not None and proc.poll() is not None and a.get("playing"):
                a["playing"] = False
                if a.get("duration"):
                    a["pos"] = float(a["duration"])
                changed = True
            if a.get("playing"):
                p = float(a.get("base_pos", 0)) + \
                    (now - float(a.get("start_time", now))) * float(a.get("speed", 1.0))
                if abs(p - float(a.get("pos", 0))) >= 0.05:
                    a["pos"] = p; changed = True
        dur = float(a.get("duration") or 0)
        if dur > 0:
            if float(a.get("pos", 0)) >= dur:
                a["pos"] = dur
                if a.get("playing"):
                    a["playing"] = False
                    changed = True
            a["pos"] = max(0.0, min(dur, float(a.get("pos", 0))))
        return changed

    def vfa_set_play(play):
        a = VFA
        if not a.get("active"):
            return
        if play and float(a.get("duration") or 0) > 0 \
                and float(a.get("pos", 0)) >= float(a["duration"]) - 0.1:
            a["pos"] = 0.0
            a["base_pos"] = 0.0
            a["start_time"] = time.monotonic()
            if a.get("backend") == "mpv":
                vfa_mpv_cmd(["seek", 0, "absolute"])
            elif a.get("backend") == "ffplay":
                vfa_start_backend()
        if a.get("backend") == "mpv":
            if vfa_mpv_cmd(["set_property", "pause", not play]) is not None:
                a["playing"] = bool(play)
                return
            vfa_start_backend()
            a["playing"] = bool(play)
            if not play:
                vfa_mpv_cmd(["set_property", "pause", True])
            return
        if a.get("backend") == "ffplay":
            proc = a.get("proc")
            if proc is not None and proc.poll() is None:
                try:
                    if play:
                        a["base_pos"] = float(a.get("pos", 0))
                        a["start_time"] = time.monotonic()
                        proc.send_signal(signal.SIGCONT)
                    else:
                        a["pos"] = float(a.get("base_pos", 0)) + \
                            (time.monotonic() - float(a.get("start_time", 0))) * float(a.get("speed", 1))
                        a["base_pos"] = a["pos"]
                        proc.send_signal(signal.SIGSTOP)
                    a["playing"] = bool(play)
                    return
                except Exception:
                    pass
            vfa_start_backend()
            a["playing"] = bool(play)
            if not play:
                try:
                    a["proc"].send_signal(signal.SIGSTOP)
                except Exception:
                    pass
            return
        a["pos"] = float(a.get("base_pos", 0)) + \
            (time.monotonic() - float(a.get("start_time", 0))) * float(a.get("speed", 1)) \
            if a.get("playing") else float(a.get("pos", 0))
        a["base_pos"] = a["pos"]
        a["start_time"] = time.monotonic()
        a["playing"] = bool(play)

    def vfa_seek(pos):
        a = VFA
        dur = float(a.get("duration") or 0)
        try:
            pos = float(pos)
        except Exception:
            pos = 0.0
        pos = max(0.0, min(dur, pos)) if dur > 0 else max(0.0, pos)
        a["pos"] = pos
        a["base_pos"] = pos
        a["start_time"] = time.monotonic()
        if a.get("backend") == "mpv":
            if vfa_mpv_cmd(["seek", pos, "absolute"]) is not None:
                return
            vfa_start_backend()
        elif a.get("backend") == "ffplay":
            vfa_start_backend()
        else:
            a["start_time"] = time.monotonic()

    def vfa_set_volume(v):
        a = VFA
        a["volume"] = max(0, min(100, int(v)))
        if a.get("backend") == "mpv":
            if vfa_mpv_cmd(["set_property", "volume", a["volume"]]) is not None:
                return
            vfa_start_backend()
        elif a.get("backend") == "ffplay":
            vfa_start_backend()

    def vfa_toggle_mute():
        a = VFA
        if int(a.get("volume", 0)) > 0:
            a["mute_prev"] = int(a["volume"])
            vfa_set_volume(0)
        else:
            vfa_set_volume(a.get("mute_prev") or 100)

    def vfa_cycle_speed():
        a = VFA
        vals = [1.0, 0.5, 2.0]
        cur = float(a.get("speed", 1.0))
        nxt = vals[(vals.index(cur) + 1) % len(vals)] if cur in vals else 1.0
        a["speed"] = nxt
        if a.get("backend") == "mpv":
            if vfa_mpv_cmd(["set_property", "speed", nxt]) is not None:
                return
            vfa_start_backend()
        elif a.get("backend") == "ffplay":
            vfa_start_backend()
        else:
            a["base_pos"] = float(a.get("pos", 0))
            a["start_time"] = time.monotonic()

    def vfa_open(ent):
        nonlocal mode, dirty
        fs = VF.get("fs")
        if not fs or not ent:
            return
        if ent.get("is_dir"):
            VF["msg"] = "文件夹不是音频文件"
            mode = MODE_VFS
            dirty = True
            return
        if not is_audio_name(ent.get("name", "")):
            VF["msg"] = "这个文件不是音频；要外部程序请用「打开方式」"
            mode = MODE_VFS
            dirty = True
            return
        if VFA.get("active"):
            vfa_close(quiet=True, keep_mode=True)
        try:
            data = fs.read_file(VF["path"] + (ent["name"],))
        except VDError as e:
            VF["msg"] = f"读取音频失败：{e}"
            mode = MODE_VFS
            dirty = True
            return
        tmpdir = tempfile.mkdtemp(prefix="vfsaudio_")
        tmp = os.path.join(tmpdir, os.path.basename(ent["name"]) or "audio")
        try:
            with open(tmp, "wb") as f:
                f.write(data)
        except OSError as e:
            shutil.rmtree(tmpdir, ignore_errors=True)
            VF["msg"] = f"音频临时文件写失败：{e}"
            mode = MODE_VFS
            dirty = True
            return
        tags, art = audio_metadata(data, ent["name"])
        duration, tags = audio_probe(tmp, tags)
        if not duration and str(tags.get("length") or "").isdigit():
            duration = float(tags["length"]) / 1000.0
        backend = (os.environ.get("FS_AUDIO_BACKEND") or "").strip().lower()
        if backend not in ("mpv", "ffplay", "silent"):
            backend = "mpv" if shutil.which("mpv") else \
                ("ffplay" if shutil.which("ffplay") else "silent")
        VFA.update({
            "active": True, "name": ent["name"], "path": VF["path"] + (ent["name"],),
            "tmp": tmp, "tmpdir": tmpdir, "size": len(data),
            "duration": max(0.0, float(duration or 0)), "pos": 0.0, "playing": True,
            "speed": 1.0, "volume": 100, "mute_prev": 100,
            "tags": tags, "art": art, "art_cache": {},
            "backend": backend, "proc": None, "mpv_sock": "", "mpv_req": 0,
            "base_pos": 0.0, "start_time": time.monotonic(), "last_query": 0.0,
            "note": "", "err": "", "painted": 0.0,
        })
        mode = MODE_VFSAUDIO
        dirty = True
        try:
            vfa_start_backend()
        except Exception as e:
            VFA["err"] = f"播放后端启动失败：{e}"
            VFA["backend"] = "silent"
            VFA["note"] = "已转为无声演示模式"
            VFA["base_pos"] = 0.0
            VFA["start_time"] = time.monotonic()
        if VFA.get("backend") == "silent" and not VFA.get("note"):
            VFA["note"] = "没找到 mpv/ffplay：界面和进度是演示模式（无声）"

    def vfa_close(quiet=False, keep_mode=False):
        nonlocal mode, dirty
        if not VFA.get("active"):
            return
        vfa_stop_proc()
        try:
            shutil.rmtree(VFA.get("tmpdir") or "", ignore_errors=True)
        except Exception:
            pass
        name = VFA.get("name") or ""
        VFA.update({
            "active": False, "name": "", "path": (), "tmp": "", "tmpdir": "",
            "size": 0, "duration": 0.0, "pos": 0.0, "playing": False,
            "speed": 1.0, "volume": 100, "mute_prev": 100,
            "tags": {}, "art": b"", "art_cache": {},
            "backend": "", "proc": None, "mpv_sock": "", "mpv_req": 0,
            "base_pos": 0.0, "start_time": 0.0, "last_query": 0.0,
            "note": "", "err": "", "painted": 0.0,
        })
        if not keep_mode:
            mode = MODE_VFS
            if not quiet:
                set_status(f"已关闭音乐播放器：{name}")
        dirty = True

    def vfa_handle_key(key):
        nonlocal dirty
        if key in ("ESC", "q", "Q"):
            vfa_close()
            dirty = True
            return True
        if key in (" ", "SPACE", "p", "P", "ENTER"):
            vfa_set_play(not VFA.get("playing"))
            dirty = True
            return True
        if key == "LEFT":
            vfa_seek(float(VFA.get("pos", 0)) - 5.0)
            dirty = True
            return True
        if key == "RIGHT":
            vfa_seek(float(VFA.get("pos", 0)) + 5.0)
            dirty = True
            return True
        if key in ("UP", "+", "="):
            vfa_set_volume(int(VFA.get("volume", 0)) + 5)
            dirty = True
            return True
        if key in ("DOWN", "-", "_"):
            vfa_set_volume(int(VFA.get("volume", 0)) - 5)
            dirty = True
            return True
        if key in ("s", "S"):
            vfa_cycle_speed()
            dirty = True
            return True
        if key in ("m", "M"):
            vfa_toggle_mute()
            dirty = True
            return True
        if key == "HOME":
            vfa_seek(0)
            dirty = True
            return True
        if key == "END":
            vfa_seek(float(VFA.get("duration", 0)))
            dirty = True
            return True
        return False

    def vfa_click(mx, my, btn, h, w):
        nonlocal dirty
        if btn & 3 != 0:
            return False
        for x1, x2, act, txt in vfa_button_boxes(h, w):
            if my == h - 1 and x1 <= mx <= x2:
                if act == "play":
                    vfa_set_play(not VFA.get("playing"))
                elif act == "speed":
                    vfa_cycle_speed()
                elif act == "vol-":
                    vfa_set_volume(int(VFA.get("volume", 0)) - 5)
                elif act == "vol+":
                    vfa_set_volume(int(VFA.get("volume", 0)) + 5)
                elif act == "close":
                    vfa_close()
                dirty = True
                return True
        y, bx, bw, left, right = vfa_progress_geo(h, w)
        if my == y and bx <= mx <= bx + bw:
            ratio = (mx - bx) / max(1, bw - 1)
            vfa_seek(ratio * float(VFA.get("duration", 0)))
            dirty = True
            return True
        vy, vx, vw, lab = vfa_volume_geo(h, w)
        if my == vy and vx <= mx <= vx + vw:
            ratio = (mx - vx) / max(1, vw - 1)
            vfa_set_volume(int(round(ratio * 100)))
            dirty = True
            return True
        return False

    def vf_open_selected():
        """列表里选中/光标所在的镜像或压缩包，菜单直接打开（不再让人输路径）"""
        nonlocal mode, dirty
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        if not ents:
            set_status("先在列表里选中镜像/压缩包，或把光标停在那上面")
            return
        if len(ents) > 1:
            set_status(f"一次只开一个：现在勾了 {len(ents)} 项，先取消多余勾选")
            return
        ent = ents[0]
        if ent.get("is_dir"):
            set_status("选中的是文件夹：要开的是 .img / .vmdk / .vhd / .zip / .tar")
            return
        path = ent["path"]
        if VF.get("fs") or VF.get("img"):
            vf_close(quiet=True)
        vf_load(path)
        if mode not in (MODE_VFS, MODE_VFSPICK):
            set_status((VF.get("msg") or "这个文件不是镜像也不是压缩包")[:150])
        dirty = True

    def vf_open_load_page(prefill=""):
        nonlocal mode, dirty
        VF["pathbuf"] = prefill or VF.get("img_path", "")
        VF["pathcur"] = len(VF["pathbuf"])
        VF["note"] = ""
        mode = MODE_VFSLOAD
        dirty = True

    VF_FILE_MENU = [
        ("打开 / 预览", "open"),
        ("播放音频（TUI 音乐播放器）", "audio"),
        ("打开方式…（临时解压，退出写回）", "openwith"),
        ("复制", "copy"),
        ("剪切", "cut"),
        ("粘贴", "paste"),
        ("全选", "select_all"),
        ("取消全选", "clear_sel"),
        ("粉碎删除（永久，零覆写）", "shred"),
        ("新建 ▶ 文件…", "new_file"),
        ("新建 ▶ 文件夹…", "new_dir"),
        ("新建 ▶ 文本文档（进编辑器）", "new_text"),
        ("新建 ▶ 公文包", "new_brief"),
        ("新建 ▶ 联系人名片 (.vcf)", "new_vcf"),
        ("重命名…", "rename"),
        ("属性 / 设置属性…", "props"),
        ("导出到本机…", "export"),
        ("从本机导入…", "import"),
        ("刷新", "refresh"),
        ("关闭镜像 / 压缩包", "close"),
    ]

    def vf_menu_open():
        nonlocal mode, dirty
        VF["menu_sel"] = 0
        mode = MODE_VFSMENU
        dirty = True

    def vf_current_entry():
        if not VF["entries"]:
            return None
        return VF["entries"][min(VF["sel"], len(VF["entries"]) - 1)]

    def vf_menu_action(act):
        nonlocal mode, dirty
        fs = VF.get("fs")
        ent = vf_current_entry()
        if act == "open":
            if not ent:
                VF["msg"] = "当前目录为空"
            elif ent["is_dir"]:
                VF["path"] = VF["path"] + (ent["name"],)
                VF["sel"] = 0
                VF["selected"].clear()
                mode = MODE_VFS
                vf_refresh()
                set_status(f"进入目录 /{ '/'.join(VF['path']) }")
            else:
                mode = MODE_VFS
                if is_audio_name(ent["name"]):
                    vfa_open(ent)
                else:
                    vf_open_view(ent)
        elif act == "audio":
            if not ent:
                VF["msg"] = "当前目录为空"
            elif ent["is_dir"]:
                VF["msg"] = "文件夹不是音频文件"
            elif not is_audio_name(ent["name"]):
                VF["msg"] = "这个文件不是音频；要外部程序请用「打开方式」"
            else:
                vfa_open(ent)
        elif act == "openwith":
            if ent:
                vf_openwith_start(ent)
            else:
                VF["msg"] = "当前目录为空"
        elif act in ("copy", "cut"):
            vf_clipboard("copy" if act == "copy" else "cut")
            mode = MODE_VFS
        elif act == "paste":
            vf_paste()
            mode = MODE_VFS
        elif act == "select_all":
            vf_select_all()
            mode = MODE_VFS
        elif act == "clear_sel":
            VF["selected"].clear()
            VF["msg"] = "已取消全选"
            mode = MODE_VFS
            dirty = True
        elif act == "shred":
            vf_shred_selected()
            mode = MODE_VFS
        elif act == "new_file":
            vf_name_start("file", "新建文件（空文件）")
        elif act == "new_dir":
            vf_name_start("dir", "新建文件夹")
        elif act == "new_text":
            vf_new_text()
            mode = MODE_VFS
        elif act == "new_brief":
            vf_new_brief()
            mode = MODE_VFS
        elif act == "new_vcf":
            vf_new_vcf()
            mode = MODE_VFS
        elif act == "rename":
            if not ent:
                VF["msg"] = "当前目录为空"
            else:
                VF["nameraw"] = ent["name"]
                vf_name_start("rename", f"重命名：{ent['name']}", ent["name"])
        elif act == "props":
            if ent:
                vf_props_open()
            else:
                vf_show_info()
                mode = MODE_VFS
        elif act == "export":
            if ent:
                vf_export(ent)
            else:
                VF["msg"] = "当前目录为空"
            mode = MODE_VFS
        elif act == "import":
            vf_name_start("import", "从本机导入文件（宿主机路径）")
        elif act == "refresh":
            vf_refresh(keep_sel=True)
            VF["selected"].clear()
            mode = MODE_VFS
            set_status("已刷新")
        elif act == "close":
            mode = MODE_LIST
            vf_close()
        if mode == MODE_VFSMENU:
            mode = MODE_VFS
        dirty = True

    def menu_entries(idx):
        """菜单实际条目：Edit 里按当前选中内容动态插入「使用 ClamAV 扫描」"""
        base = MENUS[idx][1]
        if idx == 1 and clam_targets_a_dir():
            return base + [("使用 ClamAV 扫描（clamscan）", "", "clamscan")]
        return base

    def menu_action(act):
        """执行菜单条目；返回 True 表示要退出程序"""
        nonlocal mode, find_query, find_cur, find_note, dirty
        nonlocal cmd_buffer, cmd_cur, cmd_error, cmd_note, cmd_search_mode
        nonlocal cmd_search_q, cmd_search_pos, cmd_hist_idx, cmd_draft
        if act == "quit":
            if VF.get("img"):
                vf_close(quiet=True)
            return True
        if act == "gotty":
            open_tool_dialog("gotty")
        elif act == "filebrowser":
            open_tool_dialog("filebrowser")
        elif act == "new_text":
            host_new_text()
        elif act == "new_brief":
            host_new_briefcase()
        elif act == "new_vcf":
            host_new_vcf()
        elif act == "vfs_load":
            vf_open_selected()
        elif act == "vfs_unload":
            if VF.get("fs") or VF.get("img"):
                vf_close()
            else:
                set_status("现在没有打开镜像或压缩包")
        elif act == "open":
            run_default_open()
        elif act == "advopen":
            open_adv_open()
        elif act == "newterm":
            open_terminal_here()
        elif act == "services":
            open_services()
        elif act == "new_tab":
            new_tab()
        elif act == "dup_tab":
            new_tab(current_pwd)
        elif act == "close_tab":
            close_tab()
        elif act == "next_tab":
            next_tab()
        elif act == "prev_tab":
            prev_tab()
        elif act == "openwith":
            open_openwith()
        elif act == "tab_rename":
            open_tab_rename()
        elif act == "tab_color":
            tab_cycle_color(1)
        elif act == "tab_list":
            open_pick("标签页", [(f"{i + 1}. {tab_title(i)}"
                                  f"{'  ←当前' if i == tab_idx else ''}", i)
                                 for i in range(len(tabs))], "tab", "")
        elif act == "copy":
            clipboard_mark("copy")
        elif act == "cut":
            clipboard_mark("cut")
        elif act == "paste":
            clipboard_paste()
        elif act == "shred":
            shred_from_selection()
        elif act == "mkdir":
            open_new_folder()
        elif act == "rename":
            open_quick_rename()
        elif act == "permdelete":
            delete_from_selection()
        elif act == "props":
            open_props()
        elif act == "dirprops":
            open_folder_props()
        elif act == "folderopts":
            open_foldopts()
        elif act == "toggle_hidden":
            PREFS["show_hidden"] = not bool(PREFS.get("show_hidden"))
            save_prefs()
            refresh_after_options()
            set_status(f"显示隐藏文件: {'ON' if PREFS['show_hidden'] else 'OFF'}")
        elif act == "toggle_ext":
            PREFS["hide_ext"] = not bool(PREFS.get("hide_ext"))
            save_prefs()
            refresh_after_options()
            set_status(f"隐藏已知文件类型的扩展名: "
                       f"{'ON' if PREFS['hide_ext'] else 'OFF'}")
        elif act == "toggle_dirsfirst":
            PREFS["dirs_first"] = not bool(PREFS.get("dirs_first", True))
            save_prefs()
            refresh_after_options()
            set_status(f"文件夹优先: {'ON' if PREFS['dirs_first'] else 'OFF'}")
        elif act == "cycle_sort":
            cur = PREFS.get("sort_key", "name")
            if cur not in SORT_KEYS:
                cur = "name"
            PREFS["sort_key"] = SORT_KEYS[(SORT_KEYS.index(cur) + 1) % len(SORT_KEYS)]
            save_prefs()
            refresh_after_options()
            set_status(f"排序方式: {SORT_LABELS[PREFS['sort_key']]}")
        elif act == "select_all":
            select_all_entries()
        elif act == "clear_sel":
            clear_selection()
        elif act == "invert_sel":
            invert_selection()
        elif act == "clear_clip":
            clear_clipboard()
        elif act == "find":
            mode = MODE_FIND
            find_query = ""
            find_cur = len(find_query)
            find_note = ""
        elif act == "refresh":
            rescan_directory()
            set_status("已刷新")
        elif act == "smart_refresh":
            smart_refresh()
        elif act == "export_html":
            open_tool_dialog("html")
        elif act == "clamscan":
            clam_open()
        elif act == "up_dir":
            safe_enter_dir(os.path.dirname(current_pwd.rstrip("/")) or "/")
        elif act == "back":
            nav_jump(-1)
        elif act == "fwd":
            nav_jump(1)
        elif act in ("root_menu", "root_disks"):
            DK["root_level"] = 1 if act == "root_disks" else 0
            DK["root_sel"] = 0
            DK["root_sub"] = 0
            mode = MODE_ROOT
            if not DK["disks"]:
                dk_scan_disks()
            DK["msg"] = ""
            dirty = True
        elif act == "help":
            mode = MODE_HELP
        elif act == "about":
            mode = MODE_ABOUT
        elif act == "prefs":
            mode = MODE_PREFS
        elif act == "version":
            mode = MODE_ABOUT
        elif act == "open_path":
            mode = MODE_CMDLINE
            cmd_buffer = "cd "
            cmd_cur = len(cmd_buffer)
            cmd_error = ""
            cmd_note = ""
            cmd_search_mode = False
            cmd_search_q = ""
            cmd_search_pos = None
            cmd_hist_idx = len(hist_list)
            cmd_draft = ""
        dirty = True
        return False

    def prop_field_value(field):
        """取当前路径某个可编辑字段的显示值（真读磁盘，失败给空）"""
        try:
            st = os.lstat(prop_path)
        except OSError:
            return ""
        if field == "name":
            return os.path.basename(prop_path.rstrip("/"))
        if field == "perm":
            return oct(st.st_mode & 0o777)[2:]
        if field == "mtime":
            return fmt_time(st.st_mtime)
        return ""

    def refresh_props():
        nonlocal prop_text
        prop_text = props_lines([prop_path])

    def enter_props_edit():
        nonlocal mode, prop_edit_idx, prop_msg, dirty
        if not prop_path:
            prop_msg = ("属性编辑只支持单选：按 ESC 回列表，取消其余勾选只留一个，"
                        "再 Alt+Enter / :props 打开")
            dirty = True
            return
        if not os.path.lexists(prop_path):
            set_status("项目已不存在，无法编辑")
            return
        prop_edit_idx = 0
        prop_msg = ""
        mode = MODE_PROPS_EDIT
        dirty = True

    def begin_prop_entry():
        nonlocal mode, prop_edit_buf, prop_cur, prop_msg, dirty
        field = PROP_FIELDS[prop_edit_idx][0]
        # 输入框故意留空：老值是"整体替换"，不能只改后缀。
        # 以前预填当前值，用户直接在后面追加 → "644755" 这种非法值必然校验失败。
        prop_edit_buf = ""
        prop_cur = 0
        prop_msg = f"当前值：{prop_field_value(field)}（留空=不改，回车保存）"
        mode = MODE_PROPS_ENTRY
        dirty = True

    def apply_prop_edit():
        """把 prop_edit_buf 应用到当前字段 -> (ok, msg)"""
        nonlocal prop_path, prop_title, prop_msg, dirty
        field = PROP_FIELDS[prop_edit_idx][0]
        raw = prop_edit_buf.strip()
        if not raw:
            return True, "未改动"
        parent = os.path.dirname(prop_path.rstrip("/")) or "/"
        if field == "name":
            if "/" in raw or raw in (".", ".."):
                return False, "名称不能包含 /，也不能是 . 或 .."
            target = os.path.join(parent, raw)
            if target == prop_path:
                return True, "名称未变"
            if os.path.lexists(target):
                return False, f"同名已存在: {raw}"
            try:
                os.rename(prop_path, target)
            except PermissionError:
                return False, "无权限重命名（Android 存储目录常见，检查 MANAGE_EXTERNAL_STORAGE）"
            except OSError as e:
                return False, f"重命名失败: {getattr(e, 'strerror', None) or e}"
            prop_path = target
            prop_title = raw
            rescan_directory()
            return True, f"已重命名为 {raw}"
        st = None
        try:
            st = os.lstat(prop_path)
        except OSError as e:
            return False, f"无法读取属性: {getattr(e, 'strerror', None) or e}"
        if field == "perm":
            low = raw.lower()
            if low.startswith("0o"):
                digits = low[2:]
            elif low.startswith("0x"):
                digits = low[2:]
            else:
                digits = low
            try:
                val = int(digits, 8)
            except ValueError:
                return False, "权限要写成八进制，例如 644 / 755 / 600"
            if val < 0 or val > 0o7777:
                return False, "权限范围 0000-7777"
            try:
                os.chmod(prop_path, val)
            except (PermissionError, OSError) as e:
                # Android /sdcard 是 FUSE 假文件系统，权限位是虚拟的（chmod 一律 EPERM）。
                # 退一步试 shell chmod（Termux 里有时能绕过一层），仍失败就给明确说明。
                sh = shutil.which("chmod")
                ok = False
                if sh:
                    try:
                        ok = subprocess.call([sh, oct(val)[2:], prop_path],
                                             stdout=subprocess.DEVNULL,
                                             stderr=subprocess.DEVNULL) == 0
                    except (OSError, ValueError):
                        ok = False
                if ok:
                    return True, f"权限已改为 {oct(val)[2:]}（经 chmod 命令）"
                err = getattr(e, "strerror", None) or e
                if str(prop_path).startswith(("/sdcard", "/storage/emulated")):
                    return False, (f"{err}：/sdcard 是 FUSE 假文件系统，权限位固定为 644/755，"
                                   "系统层面不允许改（改到 /data/data 或 $HOME 下才有效）")
                return False, f"chmod 失败：{err}"
            return True, f"权限已改为 {oct(val)[2:]}"
        if field == "mtime":
            ts = parse_time_input(raw, st.st_mtime)
            if ts is None:
                return False, "时间格式：2026-11-27 / 2026-11-27 15:30:00 / +3（天后） / now"
            try:
                os.utime(prop_path, (st.st_atime, ts))
            except (PermissionError, OSError) as e:
                # 同样退一步用 touch -m（部分 ROM 的 FUSE 只放行 toybox 的 touch）
                touch = shutil.which("touch")
                stamp = time.strftime("%Y%m%d%H%M.%S", time.localtime(ts))
                ok = False
                if touch:
                    try:
                        ok = subprocess.call([touch, "-m", "-t", stamp, prop_path],
                                             stdout=subprocess.DEVNULL,
                                             stderr=subprocess.DEVNULL) == 0
                    except (OSError, ValueError):
                        ok = False
                if ok:
                    return True, f"修改时间已改为 {fmt_time(ts)}（经 touch -m）"
                err = getattr(e, "strerror", None) or e
                return False, f"utime 失败：{err}"
            return True, f"修改时间已改为 {fmt_time(ts)}"
        return False, "该字段不可编辑"

    def shred_from_selection():
        """BACKSPACE：选中项直接进粉碎确认流程（不绕过两级确认）"""
        nonlocal all_selected_entries, mode, dirty, delete_mode
        delete_mode = "shred"
        ents, err = target_entries()
        if err:
            set_status(err)
            return
        all_selected_entries = ents
        mode = MODE_CONFIRM1
        dirty = True

    def compute_search_matches(kw):
        kw_low = kw.lower()
        if not kw_low:
            return []
        return [i for i, e in enumerate(original_scan_entries)
                if kw_low in e["name"].lower()]

    def _scroll_to(idx):
        nonlocal view_offset, dirty
        h, _ = stdscr.getmaxyx()
        max_lines = (h - 1) - 4
        if max_lines < 1:
            max_lines = 1
        if idx < view_offset:
            view_offset = idx
        elif idx >= view_offset + max_lines:
            view_offset = idx - max_lines + 1
        dirty = True

    def goto_next_match():
        nonlocal cursor_idx, current_match_idx
        if not search_matches:
            return
        current_match_idx = (current_match_idx + 1) % len(search_matches)
        cursor_idx = search_matches[current_match_idx]
        _scroll_to(cursor_idx)

    def goto_prev_match():
        nonlocal cursor_idx, current_match_idx
        if not search_matches:
            return
        current_match_idx = (current_match_idx - 1) % len(search_matches)
        cursor_idx = search_matches[current_match_idx]
        _scroll_to(cursor_idx)

    def select_invert():
        nonlocal dirty
        for idx, ent in enumerate(original_scan_entries):
            if ent.get("is_parent_link"):
                continue
            if idx in selected_set:
                selected_set.discard(idx)
            else:
                selected_set.add(idx)
        dirty = True

    def select_multi_condition(raw_args):
        nonlocal dirty
        try:
            tokens = shlex.split(raw_args)
        except ValueError:
            return (0, "parse error: bad quote")
        name_pattern = want_type = size_interval = mtime_spec = mdate_spec = None
        i = 0
        while i < len(tokens):
            t = tokens[i]
            if t == "-t":
                i += 1
                if i >= len(tokens):
                    return (0, "-t need f/d arg")
                v = tokens[i].lower()
                if v in ("f", "d"):
                    want_type = v
                else:
                    return (0, "-t only accept f or d")
            elif t == "-size":
                i += 1
                if i >= len(tokens):
                    return (0, "-size need [min,max]")
                sp = parse_size_interval_spec(tokens[i])
                if sp is None:
                    return (0, f"bad size spec:{tokens[i]}")
                size_interval = sp
            elif t == "-mtime":
                i += 1
                if i >= len(tokens):
                    return (0, "-mtime need ±n days")
                mp = parse_mtime_spec(tokens[i])
                if mp is None:
                    return (0, f"bad mtime spec:{tokens[i]}")
                mtime_spec = mp
            elif t == "-mdate":
                i += 1
                if i >= len(tokens):
                    return (0, "-mdate need >YYYY-MM-DD")
                md = parse_mdate_spec(tokens[i])
                if md is None:
                    return (0, f"bad mdate spec:{tokens[i]}")
                mdate_spec = md
            elif not t.startswith("-"):
                if name_pattern is None:
                    name_pattern = t
                else:
                    return (0, "multiple name pattern not supported")
            else:
                return (0, f"unknown flag {t}")
            i += 1

        hit = 0
        now = time.time()
        for idx, ent in enumerate(original_scan_entries):
            if ent.get("is_parent_link"):
                continue
            if not os.path.exists(ent["path"]):
                continue
            ok = True
            if name_pattern is not None and name_pattern.lower() not in ent["name"].lower():
                ok = False
            if want_type is not None and ok:
                if want_type == "f" and not os.path.isfile(ent["path"]):
                    ok = False
                if want_type == "d" and not ent["is_dir"]:
                    ok = False
            if size_interval is not None and ok:
                min_b, max_b = size_interval
                try:
                    sz = os.stat(ent["path"]).st_size
                except OSError:
                    ok = False
                    sz = 0
                if ok:
                    if min_b is not None and sz < min_b:
                        ok = False
                    if max_b is not None and sz > max_b:
                        ok = False
            if mtime_spec is not None and ok:
                op, days = mtime_spec
                try:
                    dd = (now - os.stat(ent["path"]).st_mtime) / 86400.0
                except OSError:
                    ok = False
                    dd = 0
                if ok:
                    if op == ">" and not dd > days:
                        ok = False
                    elif op == "<" and not dd < days:
                        ok = False
            if mdate_spec is not None and ok:
                op, tts = mdate_spec
                try:
                    fts = os.stat(ent["path"]).st_mtime
                except OSError:
                    ok = False
                    fts = 0
                if ok:
                    if op == ">" and not fts > tts:
                        ok = False
                    elif op == "<" and not fts < tts:
                        ok = False
                    elif op == "=" and not int(fts / 86400) == int(tts / 86400):
                        ok = False
            if ok:
                selected_set.add(idx)
                hit += 1
        dirty = True
        return (hit, f"selected {hit} items")

    rescan_directory()

    # 命令行参数是文件 → 定位到它并预勾选
    if START_FILE:
        base = os.path.basename(START_FILE)
        for i, e in enumerate(original_scan_entries):
            if e.get("is_parent_link"):
                continue
            if e["name"] == base:
                cursor_idx = i
                selected_set.add(i)
                _scroll_to(i)
                set_status(f"启动参数已定位: {START_FILE}")
                break
        else:
            set_status(f"启动参数中的文件不在当前目录: {START_FILE}")

    while True:
        # 任何来源的目录切换（ENTER 进目录 / cd / cd - / 镂空回退）都记入历史
        if not nav_moving and current_pwd != nav_seen:
            nav_hist = nav_hist[:nav_idx + 1]
            if not nav_hist or nav_hist[-1] != current_pwd:
                nav_hist.append(current_pwd)
            nav_idx = len(nav_hist) - 1
            nav_seen = current_pwd

        if dirty:
            stdscr.erase()
            h, w = stdscr.getmaxyx()
            btn_row = h - 1

            rendered_buttons = []
            bx = 0
            gap = 2
            for (bname, action) in btn_defs:
                b_len = len(bname)
                rendered_buttons.append({"name": bname, "action": action,
                                         "x1": bx, "x2": bx + b_len - 1})
                bx += b_len + gap

            if mode in (MODE_LIST, MODE_MENU, MODE_TOOLDLG,
                        MODE_SERVICES, MODE_TOOLPICK):
                clip_tag = ""
                if clip_items:
                    clip_tag = f" | 📋{len(clip_items)}{'✂' if clip_mode == 'cut' else ''}"
                # 顶部菜单栏 File / Edit / View / Window / Help
                menu_x = []
                mx = 0
                active_menu = menu_idx if mode == MODE_MENU else -1
                for mi, (mtitle, _its) in enumerate(MENUS):
                    menu_x.append(mx)
                    put(0, mx, f" {mtitle} ",
                        curses.A_REVERSE if mi == active_menu else curses.A_BOLD)
                    mx += len(mtitle) + 2
                if search_mode:
                    trail = f"│ 🔍 /{search_keyword} ENTER=确认 ESC=取消"
                else:
                    trail = f"│ 📂 {current_pwd}{clip_tag}"
                put(0, mx + 1, clip(trail, max(0, w - mx - len(VERSION) - 4)))
                put(0, max(0, w - len(VERSION) - 2), VERSION, curses.A_DIM)
                put(1, 0, "-" * (w - 1))

                max_lines = btn_row - 4
                if max_lines < 1:
                    max_lines = 1
                if cursor_idx < view_offset:
                    view_offset = cursor_idx
                if cursor_idx >= view_offset + max_lines:
                    view_offset = cursor_idx - max_lines + 1
                if view_offset < 0:
                    view_offset = 0

                for di in range(max_lines):
                    ri = view_offset + di
                    if ri >= len(scan_entries):
                        break
                    ent = scan_entries[ri]
                    marker = "[✓]" if ri in selected_set else "[ ]"
                    icon = icon_cell(file_icon(
                        ent["name"], bool(ent["is_dir"]),
                        bool(ent.get("is_parent_link"))))
                    attr = curses.A_REVERSE if ri == cursor_idx else curses.A_NORMAL
                    show_size = bool(PREFS.get("show_size"))
                    show_mtime = bool(PREFS.get("show_mtime"))
                    show_perm = bool(PREFS.get("show_perm"))
                    show_type = bool(PREFS.get("show_type")) and w >= 80
                    type_w = 26
                    disp_name = ent["name"]
                    if (PREFS.get("hide_ext") and not ent.get("is_dir")
                            and not ent.get("is_parent_link")
                            and "." in disp_name[1:] and not disp_name.endswith(".")):
                        stem, ext = disp_name.rsplit(".", 1)
                        if stem and ext:
                            disp_name = stem
                    head = f"{marker} {icon} {disp_name}"
                    col_total = ((type_w if show_type else 0)
                                 + (10 if show_size else 0)
                                 + (13 if show_mtime else 0)
                                 + (6 if show_perm else 0))
                    if col_total and not ent.get("is_parent_link"):
                        put(2 + di, 0, clip(head, max(6, w - 1 - col_total)), attr)
                        cx = w - 1 - col_total
                        if show_type:
                            ex = (ent.get("mode") or 0) & 0o111
                            put(2 + di, cx, clip(file_type_desc(
                                ent["name"], bool(ent["is_dir"]),
                                False, bool(ex)), type_w - 1), attr,
                                maxcols=type_w - 1)
                            cx += type_w
                        if show_size:
                            put(2 + di, cx,
                                human_size(ent.get("size") or 0).rjust(8), attr)
                            cx += 10
                        if show_mtime:
                            put(2 + di, cx, time.strftime(
                                "%m-%d %H:%M",
                                time.localtime(ent.get("mtime") or 0)).rjust(11), attr)
                            cx += 13
                        if show_perm:
                            put(2 + di, cx,
                                perm_short(ent.get("mode"),
                                           bool(ent.get("is_dir"))).rjust(5), attr)
                    else:
                        put(2 + di, 0, head, attr, maxcols=w - 1)
                    if (not ent.get("is_dir") and not ent.get("is_parent_link")
                            and ent["name"].lower().endswith(".pdf")):
                        # Adobe 那个「A」：一个带缺口的三角，红笔画在底色上
                        put(2 + di, 4, "△", pdf_badge_attr, maxcols=2)

                sy = btn_row - 1
                if search_mode:
                    put(sy, 0, f"/{search_keyword}", curses.A_REVERSE)
                else:
                    left = f"Sel:{len(selected_set)} | ?:键位"
                    if status_msg:
                        put(sy, 0, f"⚠ {status_msg}  |  {left}",
                            curses.A_BOLD | curses.A_REVERSE)
                    else:
                        put(sy, 0, f"↑↓移动 SPACE勾选 ENTER进目录 BS粉碎 ^C/^X/^V ^F搜索 ALT+←/→ {left}")

                for rb in rendered_buttons:
                    if rb["x1"] >= w:
                        break
                    put(btn_row, rb["x1"], rb["name"], curses.A_BOLD | curses.A_REVERSE,
                        maxcols=w - rb["x1"] - 1)

                if XFER.get("active") and XFER.get("minimized"):
                    k = "移动" if XFER["kind"] == "move" else "复制"
                    pct = (XFER["done_bytes"] / max(1, XFER["total_bytes"])) * 100 \
                        if XFER.get("total_bytes") else 0
                    put(btn_row, 0, " " * max(1, w - 1), curses.A_NORMAL)
                    put(btn_row, 0,
                        f"📦 {k}后台 {pct:.0f}%  {human_size(XFER['speed'])}/s  F8 查看",
                        curses.A_BOLD | curses.A_REVERSE, maxcols=w - 1)

                # ---- 底部标签页栏 ----
                tab_row = btn_row - 2
                tab_boxes = []
                tx = 0
                for ti in range(len(tabs)):
                    title = tab_title(ti)
                    colored = tab_color(ti)
                    label = (f" {ti + 1} {clip(title, 14)}" +
                             (f" ●{TAB_COLOR_NAMES[colored][0]} " if colored else " "))
                    wl = text_width(label)
                    if tx + wl + 3 >= w:
                        label = f" {ti + 1} "
                        wl = text_width(label)
                    put(tab_row, tx, label, tab_attr(ti, ti == tab_idx))
                    tab_boxes.append((tx, tx + wl - 1, ti, "switch"))
                    tx += wl
                    if len(tabs) > 1:
                        put(tab_row, tx, "×", curses.A_BOLD)
                        tab_boxes.append((tx, tx, ti, "close"))
                        tx += 1
                    tx += 1
                put(tab_row, tx, " [+] ", curses.A_BOLD)

                # ---- 菜单下拉 ----
                if mode == MODE_MENU:
                    items = [(menu_open_label() if _a == "open" else lbl, hk, _a)
                             for (lbl, hk, _a) in menu_entries(menu_idx)]
                    lbl_w = max(text_width(lbl) for (lbl, _hk, _a) in items)
                    hk_w = max(len(hk) for (_lbl, hk, _a) in items)
                    # 框宽（列）：左右边框各 1 + 内边距 1 + 文字区 + 空隙 2 + 快捷键区 + 内边距 1
                    inner = lbl_w + hk_w + 4
                    box_w = inner + 2
                    bx0 = min(menu_x[menu_idx], max(0, w - box_w - 1))
                    vis = max(1, min(len(items), tab_row - 3))
                    off = 0
                    if menu_sel >= vis:
                        off = menu_sel - vis + 1
                    put(2, bx0, "┌" + "─" * inner + "┐", curses.A_BOLD)
                    for k, (lbl, hk, _a) in enumerate(items[off:off + vis]):
                        row = 3 + k
                        attr = curses.A_REVERSE if (off + k) == menu_sel else curses.A_NORMAL
                        pad = lbl_w - text_width(lbl) + 2
                        text = lbl + " " * max(1, pad) + hk.rjust(hk_w)
                        pad_r = max(0, inner - 2 - text_width(text))
                        line = "│ " + text + " " * pad_r + " │"
                        put(row, bx0, line, attr)
                    put(3 + vis, bx0, "└" + "─" * inner + "┘", curses.A_BOLD)

            elif mode == MODE_PREVIEW:
                put(0, 0, "📋 Preview selected items (Folders will RECURSIVELY shred)", curses.A_BOLD)
                put(1, 0, "=" * (w - 1))
                y = 2
                missing_n = 0
                for idx, ent in enumerate(all_selected_entries):
                    if ent.get("is_parent_link"):
                        continue
                    typ = "FOLDER(RECURSIVE)" if ent["is_dir"] else "FILE"
                    try:
                        exists = os.path.exists(ent["path"])
                    except OSError:
                        exists = False
                    if not exists:
                        missing_n += 1
                    tag = "" if exists else "  [已不存在,将跳过]"
                    if y >= btn_row - 1:
                        break
                    put(y, 0, f"[{idx + 1}] {typ}: {ent['path']}{tag}")
                    y += 1
                foot = "ENTER → Confirm | ESC Back"
                if missing_n:
                    foot = f"⚠ {missing_n} 项已不存在将被跳过 | " + foot
                put(btn_row - 1, 0, foot)
                put(btn_row, 0, "[Quit]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_CONFIRM1:
                n_sel = len([e for e in all_selected_entries
                             if not e.get("is_parent_link")])
                if delete_mode == "unlink":
                    msg = f"⚠ FIRST CONFIRM: {n_sel} item(s) will be DELETED!"
                    warn = "No overwrite: just remove the directory entry (still permanent)"
                else:
                    msg = f"⚠ FIRST CONFIRM: {n_sel} item(s) will be shredded!"
                    warn = "Folders will recursively overwrite ALL inner files!"
                prompt = "Press ENTER to continue to SECOND confirmation, ESC cancel"
                put(h // 2 - 2, max(0, w // 2 - len(msg) // 2), msg, curses.A_BOLD | curses.A_REVERSE)
                put(h // 2 - 1, max(0, w // 2 - len(warn) // 2), warn)
                put(h // 2, max(0, w // 2 - len(prompt) // 2), prompt)
                put(btn_row, 0, "[Quit]  [Cancel]  [NextConfirm]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_CONFIRM2:
                if delete_mode == "unlink":
                    msg = "🚨 FINAL CONFIRM: DELETED FILES CANNOT BE RESTORED!"
                    prompt = ">> ENTER START DELETING | ESC ABORT <<"
                else:
                    msg = "🚨 FINAL CONFIRM: DATA CANNOT BE RESTORED AFTER SHREDDING!"
                    prompt = ">> ENTER START SHREDDING | ESC ABORT <<"
                put(h // 2 - 1, max(0, w // 2 - len(msg) // 2), msg, curses.A_BOLD | curses.A_REVERSE)
                put(h // 2, max(0, w // 2 - len(prompt) // 2), prompt)
                btag = "[START DELETE]" if delete_mode == "unlink" else "[START SHRED]"
                put(btn_row, 0, "[Quit]  [Abort]  " + btag,
                    curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_SHREDDING:
                split_x = max(10, w // 2)
                put(0, 0, "📌 Processing Path", curses.A_BOLD)
                put(1, 0, "-" * (split_x - 1))
                left_h = btn_row - 3
                if current_global_idx < len(total_file_list):
                    cp = total_file_list[current_global_idx]
                    put(2, 0, f">>> {cp}", curses.A_REVERSE, maxcols=split_x - 1)
                    hy = 3
                    for hi in range(max(0, current_global_idx - (left_h - 3)), current_global_idx):
                        if hy >= left_h + 2:
                            break
                        put(hy, 0, f"✓ {total_file_list[hi]}", maxcols=split_x - 1)
                        hy += 1
                put(0, split_x, "✅ Shred Status", curses.A_BOLD)
                put(1, split_x, "-" * max(0, w - split_x - 1))
                gd, gt = current_global_idx, total_file_count
                gp = int(gd / gt * 100) if gt else 0
                put(2, split_x, f"Total: {gd}/{gt}  {gp}%")
                bw = max(1, w - split_x - 4)
                bf = int(bw * gp / 100)
                put(3, split_x, f"[{'#' * bf}{'-' * (bw - bf)}]")
                put(5, split_x, f"Current File: {current_file_pct}%")
                put(6, split_x, f"Status: {current_file_status}")

            elif mode == MODE_FIND:
                put(0, 0, "🔎 Search in this folder (all-round)", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"PWD: {current_pwd}", curses.A_DIM, maxcols=w - 1)
                scope = FIND_SCOPES[max(0, min(len(FIND_SCOPES) - 1,
                                              find_scope_idx))]
                opts = "  ".join(("[ " + sc + " ]") if sc == scope else sc
                                 for sc in FIND_SCOPES)
                put(4, 0, f"范围: {opts}", curses.A_BOLD)
                put(5, 0, "name contains:", curses.A_BOLD)
                put_input(6, 0, "  ", find_query, find_cur)
                if find_note:
                    put(8, 0, find_note, curses.A_BOLD | curses.A_REVERSE)
                else:
                    put(8, 0, "输入关键词后 ENTER 开始搜索（最多 800 条，涵盖隐藏项与子目录）",
                        curses.A_DIM)
                put(btn_row - 1, 0,
                    "TAB/←→ 换范围 | ENTER 搜索 | ESC 取消 | 支持 * ? 通配")
                put_input(btn_row, 0, "/", find_query, find_cur)

            elif mode == MODE_FIND_RES:
                put(0, 0, f"🔎 {find_note}", curses.A_BOLD)
                put(1, 0, f"PWD: {current_pwd}", curses.A_DIM)
                max_lines = max(1, btn_row - 4)
                off = find_window(max_lines)
                if not find_hits:
                    put(3, 0, "没有命中。BACKSPACE 回输入框改关键词，或换更短的词。",
                        curses.A_REVERSE)
                for di in range(max_lines):
                    ri = off + di
                    if ri >= len(find_hits):
                        break
                    hit = find_hits[ri]
                    try:
                        rel = os.path.relpath(hit["path"], current_pwd)
                    except ValueError:
                        rel = hit["path"]
                    icon = icon_cell(file_icon(
                        os.path.basename(hit["path"].rstrip("/")),
                        bool(hit["is_dir"])))
                    mark = ">" if ri == find_sel else " "
                    attr = curses.A_REVERSE if ri == find_sel else curses.A_NORMAL
                    put(3 + di, 0, f"{mark} {icon} {rel}", attr)
                    if (not hit["is_dir"] and
                            hit["path"].lower().endswith(".pdf")):
                        put(3 + di, 2, "△", pdf_badge_attr, maxcols=2)
                put(btn_row - 1, 0,
                    "↑↓ 选择 | ENTER 跳到该位置 | BACKSPACE 改关键词 | ESC 返回")
                put(btn_row, 0, f"[{find_sel + 1 if find_hits else 0}/{len(find_hits)}]",
                    curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_PROPS:
                put(0, 0, f"🛈 Properties: {prop_title}", curses.A_BOLD)
                put(0, max(0, w - len(VERSION) - 2), VERSION, curses.A_DIM)
                put(1, 0, "-" * (w - 1))
                max_lines = max(1, btn_row - 4)
                visible = prop_text[prop_off:prop_off + max_lines]
                y = 3
                for line in visible:
                    put(y, 0, line, maxcols=w - 1)
                    y += 1
                hint_edit = " | I 编辑属性" if prop_path else " | I 编辑(需单选)"
                if prop_msg:
                    put(btn_row - 2, 0, prop_msg, curses.A_REVERSE, maxcols=w - 1)
                if len(prop_text) > max_lines:
                    put(btn_row - 1, 0,
                        f"↑↓/PGUP/PGDN 滚动 [{prop_off + 1}-{prop_off + len(visible)}/{len(prop_text)}]"
                        f"{hint_edit} | ESC/ENTER 关闭")
                else:
                    put(btn_row - 1, 0, f"ESC / ENTER 关闭{hint_edit}")

            elif mode == MODE_PROPS_EDIT:
                put(0, 0, f"✎ Edit properties: {prop_title}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"path: {prop_path}", curses.A_DIM)
                y = 4
                for i, (fkey, flabel) in enumerate(PROP_FIELDS):
                    val = prop_field_value(fkey)
                    attr = curses.A_REVERSE if i == prop_edit_idx else curses.A_NORMAL
                    put(y + i, 0, f" {'>' if i == prop_edit_idx else ' '} {flabel:<12} "
                                  f"{val}", attr, maxcols=w - 1)
                put(4 + len(PROP_FIELDS) + 1, 0,
                    "名称 = 改名；权限 = 八进制如 644；时间 = 2026-11-27 15:30:00 / +3 / now",
                    curses.A_DIM)
                if prop_msg:
                    put(btn_row - 1, 0, prop_msg, curses.A_REVERSE)
                else:
                    put(btn_row - 1, 0, "↑↓ 选择字段 | ENTER 修改 | ESC 返回属性页")

            elif mode == MODE_PROPS_ENTRY:
                fkey, flabel = PROP_FIELDS[prop_edit_idx]
                put(0, 0, f"✎ {flabel}: {prop_title}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(3, 0, f"当前: {prop_field_value(fkey)}", curses.A_DIM)
                put(5, 0, "新值:", curses.A_BOLD)
                put_input(6, 0, "  ", prop_edit_buf, prop_cur)
                extra = {"name": "直接输入新文件名（不含路径）",
                         "perm": "输入八进制，例如 755 / 644 / 600（可带 0o 前缀）",
                         "mtime": "支持 2026-11-27  2026-11-27 15:30:00  +3/-3（天）  now"}
                put(8, 0, extra.get(fkey, ""), curses.A_DIM)
                put(9, 0, prop_msg or "ENTER 保存 | ESC 放弃")
                put_input(btn_row, 0, ">", prop_edit_buf, prop_cur)

            elif mode == MODE_HELP:
                put(0, 0, "⌨ Key map", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                max_lines = max(1, btn_row - 4)
                y = 2
                for k, desc in KEY_HELP[:max_lines]:
                    put(y, 0, f"  {k:<16} {desc}", maxcols=w - 1)
                    y += 1
                put(btn_row - 1, 0, "ESC / ENTER / q 关闭")

            elif mode == MODE_PICK:
                put(0, 0, f"📂 {pick_title}", curses.A_BOLD)
                put(1, 0, f"cmd: {cmd_buffer}")
                render_pick(pick_title, pick_items, pick_sel,
                            "↑↓选择 · ENTER确认 · ESC取消 · 也可直接点")
                put_input(btn_row, 0, ":", cmd_buffer, cmd_cur)

            elif mode == MODE_CMDLINE:
                hint = f"↑↓ 历史({len(hist_list)})"
                if hist_list and cmd_hist_idx < len(hist_list):
                    hint += f" [{cmd_hist_idx + 1}/{len(hist_list)}]"
                if cmd_search_mode:
                    qshow = cmd_search_q if cmd_search_q else "…"
                    head = (f"🔎 搜索「{qshow}」命中 {len(cmd_search_matches)} 条"
                            f" | cmd: {cmd_buffer}")
                else:
                    head = (f"📂 Command mode | ESC cancel | {hint} "
                            f"| cmd: {cmd_buffer}  | ^R 搜历史 · Tab 补全")
                put(0, 0, head, curses.A_BOLD)
                if cmd_error:
                    put(1, 0, f"⚠ {cmd_error}", curses.A_REVERSE)
                elif cmd_note:
                    put(1, 0, cmd_note)

                # 历史浏览：显示当前光标附近若干条，当前项高亮
                y = 3 if (cmd_error or cmd_note) else 2
                max_lines = btn_row - y - 1
                if cmd_search_mode:
                    if cmd_search_matches:
                        items = [(hist_list[i], hist_list[i]) for i in cmd_search_matches]
                        render_pick("历史反向搜索", items, cmd_search_sel,
                                    "↑↓选择 · ENTER确认 · ESC退出搜索")
                    else:
                        put(3, 0, f"没有匹配 `{cmd_search_q}` 的历史记录，继续输入或 ESC 退出",
                            curses.A_REVERSE)
                    max_lines = 0
                if hist_list and max_lines > 0:
                    start = max(0, cmd_hist_idx - 3)
                    end = min(len(hist_list), start + max_lines)
                    if end - start < max_lines:
                        start = max(0, end - max_lines)
                    for hi in range(start, end):
                        if y >= btn_row - 1:
                            break
                        prefix = ">" if hi == cmd_hist_idx else " "
                        attr = curses.A_REVERSE if hi == cmd_hist_idx else curses.A_NORMAL
                        put(y, 0, f"{prefix} {hi + 1}: {hist_list[hi]}", attr)
                        y += 1

                put_input(btn_row, 0, ":", cmd_buffer, cmd_cur)
                put(btn_row - 1, 0, f"history file: {HISTORY_FILE}")

            elif mode == MODE_ABOUT:
                put(0, 0, f"ℹ  About FileShredder {VERSION}", curses.A_BOLD)
                put(1, 0, "=" * (w - 1))
                eng = "system shred (coreutils)" if USE_SYSTEM_SHRED else "built-in python"
                rows = [
                    ("Version", f"{VERSION} (Termux TUI)"),
                    ("Python", sys.version.split()[0]),
                    ("Platform", sys.platform),
                    ("Engine", f"{eng}, passes={PREFS['passes']}"),
                    ("History", f"{len(hist_list)} entries"),
                    ("HistoryFile", HISTORY_FILE),
                    ("PrefsFile", PREFS_FILE),
                    ("DefaultDir", PREFS["default_dir"]),
                    ("StartMode", f"{PREFS['start_mode']} ({START_MODE_LABELS.get(PREFS['start_mode'], '?')})"),
                    ("LastDir", PREFS.get("last_dir") or "(未记录)"),
                    ("CurrentDir", current_pwd),
                    ("Selected", f"{len(selected_set)} items"),
                    ("Keys", "↑↓ move/scroll · SPACE select · ENTER preview"),
                    ("", ":about:preferences 设置 · :about:about 本页 · q 退出"),
                ]
                y = 3
                for k, v in rows:
                    if y >= btn_row - 1:
                        break
                    if k:
                        put(y, 0, f"{k:<12}: {v}", maxcols=w - 1)
                    else:
                        put(y, 0, f"   {v}", maxcols=w - 1)
                    y += 1
                put(btn_row - 1, 0, "ESC / ENTER / q  →  back to list")
                put(btn_row, 0, "[Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode in (MODE_CONFIG, MODE_CONFIG_EDIT):
                put(0, 0, "⚙  about:config   ESC=back  ↑↓=move  ENTER=改值  R=从磁盘重载  s=保存  r=默认",
                    curses.A_BOLD)
                put(1, 0, "=" * (w - 1))
                y = 3
                for i, (key, kind, desc) in enumerate(CONFIG_KEYS):
                    attr = curses.A_REVERSE if i == cfg_cursor else curses.A_NORMAL
                    cur = ">" if i == cfg_cursor else " "
                    val = config_value_to_text(key, kind)
                    put(y, 0, f"{cur} {key:<18} = {val}   ({kind})", attr, maxcols=w - 2)
                    y += 1
                y += 1
                if y < btn_row - 2:
                    desc = CONFIG_KEYS[cfg_cursor][2]
                    put(y, 0, f"说明: {desc}", maxcols=w - 1)
                    y += 1
                try:
                    st = os.stat(PREFS_FILE)
                    fdesc = f"{PREFS_FILE}  {st.st_size} bytes  mtime={time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(st.st_mtime))}"
                except OSError:
                    fdesc = f"{PREFS_FILE}  (文件不存在，s 键生成)"
                if y < btn_row - 2:
                    put(y, 0, f"config file: {fdesc}", maxcols=w - 1)
                if mode == MODE_CONFIG_EDIT:
                    put_input(btn_row - 1, 0, f"{CONFIG_KEYS[cfg_cursor][0]} = ",
                              cfg_edit_buffer, cfg_edit_cur,
                              "   ENTER 确认 / ESC 取消", curses.A_BOLD)
                elif cfg_note:
                    put(btn_row - 1, 0, f"⚠ {cfg_note}", curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(btn_row - 1, 0, "R = 丢弃内存值并重新从磁盘加载（改 JSON 后按它）",
                        curses.A_BOLD | curses.A_REVERSE)
                put(btn_row, 0, "[Back]  [Reload]", curses.A_BOLD | curses.A_REVERSE)

            elif mode in (MODE_PREFS, MODE_PREFS_EDIT):
                put(0, 0, "⚙  about:preferences   ESC=back  ↑↓=move  ←→/+-=change  SPACE=toggle",
                    curses.A_BOLD)
                put(1, 0, "=" * (w - 1))
                englabel = "system shred" if USE_SYSTEM_SHRED else "built-in python"
                labels = [
                    ("Shred passes", f"{PREFS['passes']}      < ←/→ 与 + - 调整 1-9 >"),
                    ("Engine", f"{englabel}      < SPACE / ENTER 切换 >"),
                    ("Start path", f"{START_MODE_LABELS[PREFS['start_mode']]}      "
                                   "< ←/→ / ENTER 循环 4 种 >"),
                    ("Default start dir", f"{PREFS['default_dir']}      < ENTER 修改 >"),
                    ("Last used dir", f"{PREFS.get('last_dir') or '(尚未记录)'}      "
                                      "< ENTER 记为当前目录 >"),
                    ("Clear shell history", f"{len(hist_list)} 条      < ENTER 清空 >"),
                    ("Reset to defaults", "< r >"),
                    ("Back to list", "< ESC >"),
                ]
                y = 3
                for i, (lab, val) in enumerate(labels):
                    attr = curses.A_REVERSE if i == prefs_cursor else curses.A_NORMAL
                    cur = ">" if i == prefs_cursor else " "
                    put(y, 0, f"{cur} {lab:<18}: {val}", attr, maxcols=w - 2)
                    y += 1
                y += 1
                if y < btn_row - 2:
                    put(y, 0, f"本次启动来源 : {seed_src} → {current_pwd}", maxcols=w - 1)
                    y += 1
                if y < btn_row - 2:
                    put(y, 0, f"history file : {HISTORY_FILE}", maxcols=w - 1)
                    y += 1
                if y < btn_row - 2:
                    put(y, 0, f"prefs   file : {PREFS_FILE}", maxcols=w - 1)
                    y += 1
                if y < btn_row - 2:
                    put(y, 0, "改动即时原子写入 JSON，下次启动自动生效", maxcols=w - 1)
                note_row = btn_row - 1
                if mode == MODE_PREFS_EDIT:
                    put_input(note_row, 0, "新的默认起始目录: ",
                              prefs_edit_buffer, prefs_edit_cur,
                              "   ENTER 确认 / ESC 取消", curses.A_BOLD)
                elif settings_note:
                    put(note_row, 0, f"⚠ {settings_note}", curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(note_row, 0, "自动保存 · R=从磁盘重载 · r=恢复默认 · ESC 返回",
                        curses.A_BOLD | curses.A_REVERSE)
                put(btn_row, 0, "[Back]  [Reset]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_OPENWITH:
                put(0, 0, f"📂  Open with   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                if len(ow_targets) > 1:
                    put(2, 0, f"目标: {len(ow_targets)} 项 → "
                              f"{os.path.basename(ow_targets[0].rstrip('/'))} 等",
                        curses.A_DIM, maxcols=w - 1)
                else:
                    put(2, 0, f"目标: {ow_path}", curses.A_DIM, maxcols=w - 1)
                total = len(ow_items)
                max_rows = max(1, btn_row - 7)      # 行 5 … btn_row-3（末两行留给提示）
                ow_off = list_window(ow_sel, total, max_rows, ow_off)
                shown = min(max_rows, max(0, total - ow_off))
                rng = list_range_hint(ow_off, shown, total)
                put(3, 0, f"可用程序 {total} 个（只列出本机已安装的）  {rng}",
                    curses.A_DIM, maxcols=w - 1)
                if total == 0:
                    put(5, 0, "（没有可用程序，选「其他…」搜索）", curses.A_REVERSE)
                for di in range(shown):
                    i = ow_off + di
                    lab, argv = ow_items[i][0], ow_items[i][1]
                    attr = curses.A_REVERSE if i == ow_sel else curses.A_NORMAL
                    cur = ">" if i == ow_sel else " "
                    put(5 + di, 0, f"{cur} {i + 1}. {lab}", attr, maxcols=w - 3)
                if total > shown and shown:
                    if ow_off > 0:
                        put(5, w - 1, "▲", curses.A_DIM, maxcols=1)
                    if ow_off + shown < total:
                        put(5 + shown - 1, w - 1, "▼", curses.A_DIM, maxcols=1)
                if total > shown and shown > 0:
                    more = total - ow_off - shown
                    tail_hint = (f"↑ 上方还有 {ow_off} 个" if ow_off > 0 else "")
                    if more > 0:
                        tail_hint += ("  " if tail_hint else "") + f"↓ 下方还有 {more} 个"
                    put(btn_row - 2, 0, tail_hint, curses.A_DIM, maxcols=w - 1)
                if ow_note:
                    put(btn_row - 1, 0, f"选中: {ow_note}", curses.A_DIM, maxcols=w - 1)
                ext_here = assoc_ext_of(ow_path) or "（无扩展名）"
                put(4, 0, f"A 把光标项设为 {ext_here} 的关联 | "
                          "没有你要的程序？选「其他…」搜索 / Ctrl+O 浏览二进制",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Run]", curses.A_BOLD | curses.A_REVERSE)
                put(btn_row, 7, "  [Cancel]", curses.A_BOLD)
                put(btn_row, 20, "  [A=Associate]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_APPBROWSE:
                put(0, 0, f"🗂  在我的 Linux 上查找软件 · 选二进制   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"目录: {ab_path}", curses.A_DIM, maxcols=w - 1)
                if len(ow_targets) > 1:
                    put(3, 0, f"目标: {len(ow_targets)} 项（批量）   {ab_note}",
                        curses.A_DIM, maxcols=w - 1)
                else:
                    put(3, 0, f"目标: {os.path.basename(ow_path)}   {ab_note}",
                        curses.A_DIM, maxcols=w - 1)
                total = len(ab_entries)
                max_rows = max(1, btn_row - 6)      # 行 5 … btn_row-2
                ab_off = list_window(ab_sel, total, max_rows, ab_off)
                shown = min(max_rows, max(0, total - ab_off))
                rng = list_range_hint(ab_off, shown, total)
                if not total:
                    put(5, 0, "（空目录或读不了）", curses.A_REVERSE)
                elif rng:
                    put(4, 0, f"共 {total} 项  {rng}", curses.A_DIM, maxcols=w - 1)
                for di in range(shown):
                    ri = ab_off + di
                    if ri >= total:
                        break
                    nm, full, is_dir, is_exec = ab_entries[ri]
                    attr = curses.A_REVERSE if ri == ab_sel else curses.A_NORMAL
                    cur = ">" if ri == ab_sel else " "
                    if is_dir:
                        body = f"{cur} 📁 {nm}/"
                    elif is_exec:
                        body = f"{cur} ⚙ {nm} *"
                    else:
                        body = f"{cur} 📄 {nm}"
                    put(5 + di, 0, body, attr, maxcols=w - 3)
                if total > shown and shown:
                    if ab_off > 0:
                        put(5, w - 1, "▲", curses.A_DIM, maxcols=1)
                    if ab_off + shown < total:
                        put(5 + shown - 1, w - 1, "▼", curses.A_DIM, maxcols=1)
                put(btn_row - 1, 0,
                    "↑↓ 选择 | ENTER 进目录/运行 | BS 上级 | 字母跳转 | ESC 返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Run]  [Up]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_OPENSEARCH:
                put(0, 0, f"🔍  其他打开方式 · 搜索本机程序   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                if len(ow_targets) > 1:
                    put(2, 0, f"目标: {len(ow_targets)} 项（批量打开）",
                        curses.A_DIM, maxcols=w - 1)
                else:
                    put(2, 0, f"目标: {ow_path}", curses.A_DIM, maxcols=w - 1)
                progs = filtered_programs()
                total = len(progs)
                if ow_prog_sel > total - 1:
                    ow_prog_sel = max(0, total - 1)
                max_rows = max(1, btn_row - 7)      # 行 6 … btn_row-2
                os_off = list_window(ow_prog_sel, total, max_rows, os_off)
                shown = min(max_rows, max(0, total - os_off))
                rng = list_range_hint(os_off, shown, total)
                put(3, 0, f"筛选程序（共 {len(system_programs())} 个，"
                          f"命中 {total} 个）  {rng}", curses.A_BOLD)
                put_input(4, 0, "  ", ow_filter, ow_cur)
                if not total:
                    put(6, 0, "没有匹配的程序。例如 Ardour / Audacity / Audacious "
                              "需要先装（pkg install …）", curses.A_REVERSE)
                for di in range(shown):
                    ri = os_off + di
                    if ri >= total:
                        break
                    nm, full = progs[ri]
                    attr = (curses.A_REVERSE if ri == ow_prog_sel
                            else curses.A_NORMAL)
                    cur = ">" if ri == ow_prog_sel else " "
                    put(6 + di, 0, f"{cur} {ri + 1}. {nm}  {full}", attr, maxcols=w - 3)
                if total > shown and shown:
                    if os_off > 0:
                        put(6, w - 1, "▲", curses.A_DIM, maxcols=1)
                    if os_off + shown < total:
                        put(6 + shown - 1, w - 1, "▼", curses.A_DIM, maxcols=1)
                put(btn_row - 1, 0,
                    "找不到？Ctrl+O 浏览二进制 | ENTER 运行 | ESC 返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Run]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_TABNAME:
                put(0, 0, f"✎  Rename tab {tab_idx + 1}   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"PWD: {current_pwd}", curses.A_DIM, maxcols=w - 1)
                put(4, 0, "标签名（留空则跟随目录名）:", curses.A_BOLD)
                put_input(5, 0, "  ", tab_name_buf, tab_name_cur)
                put(6, 0, f"色彩标记: {TAB_COLOR_NAMES[tab_color(tab_idx)]}"
                          f"   （Alt+C 切换 / 菜单 Window → 标签颜色）",
                    curses.A_DIM)
                put(btn_row - 1, 0,
                    "ENTER 保存 | ESC 取消 | ←→ HOME END BACKSPACE DELETE 编辑")
                put(btn_row, 0, "[Save]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_ROOT:
                dk = DK
                put(0, 0, f"🛡  Root   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                lvl0 = list(DK_TREE.keys())
                cur0 = lvl0[max(0, min(dk["root_sel"], len(lvl0) - 1))]
                subs = list(DK_TREE.get(cur0, {}).keys())
                cur1 = subs[max(0, min(dk["root_sub"], len(subs) - 1))] if subs else ""
                items = (DK_TREE.get(cur0, {}).get(cur1, []) or [])
                x2 = 18
                x3 = max(46, x2 + 4 + max([text_width(x) for x in subs] or [0]) + 2)
                put(2, 0, "一级菜单", curses.A_BOLD)
                for i, lab in enumerate(lvl0):
                    sel = i == dk["root_sel"]
                    attr = (curses.A_REVERSE if sel and dk["root_level"] == 0
                            else curses.A_BOLD if sel else curses.A_NORMAL)
                    put(3 + i, 2, f"{'>' if sel else ' '} {lab}", attr)
                put(2, x2, f"二级菜单 · {cur0}", curses.A_BOLD)
                for i, lab in enumerate(subs):
                    sel = i == dk["root_sub"]
                    attr = (curses.A_REVERSE if sel and dk["root_level"] == 1
                            else curses.A_BOLD if sel else curses.A_NORMAL)
                    put(3 + i, x2 + 2, f"{'>' if sel else ' '} {lab}", attr)
                if items:
                    put(2, x3, f"三级菜单 · {cur1}", curses.A_BOLD)
                    for i, lab in enumerate(items):
                        sel = i == dk["root_item"]
                        attr = (curses.A_REVERSE if sel and dk["root_level"] == 2
                                else curses.A_BOLD if sel else curses.A_NORMAL)
                        put(3 + i, x3 + 2, f"{'>' if sel else ' '} {lab}", attr)
                # 当前磁盘概况
                dlab = "（未选磁盘）"
                if dk["disks"]:
                    nm, pth, sz = dk["disks"][min(dk["disk_idx"],
                                                 len(dk["disks"]) - 1)]
                    dlab = f"{nm}  {pth}  {dk_fmt_size(sz)}"
                put(12, 0, f"当前磁盘: {dlab}", curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "↑↓ 选择 | →/ENTER 下一级 | ← 上一级 | ESC 返回文件列表",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Open]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_XCOPY:
                xc = XC
                put(0, 0, f"🛡  Root · 磁盘数据 · {xc['title']}   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                # 源 / 目标（当前字段反显）
                try:
                    _sp, _so, s_len, s_lab = xc_resolve(
                        xc["src_kind"], xc["src_disk"], xc["src_part"], xc["src_img"])
                except ValueError:
                    s_lab, s_len = "（还没选好）", 0
                try:
                    if xc["dst_kind"] in ("image", "vmdk", "vhd"):
                        dimg = (xc["dst_img"] or "").strip()
                        exists = os.path.exists(dimg) if dimg else False
                        head = ("镜像" if xc["dst_kind"] == "image"
                                else xc["dst_kind"].upper())
                        d_lab = (f"{head} {dimg}" if dimg else "（空路径）") + (
                            "  [将覆盖]" if exists else "  [新建]")
                    else:
                        _dp, _do, d_len, d_lab = xc_resolve(
                            xc["dst_kind"], xc["dst_disk"], xc["dst_part"], "")
                except ValueError:
                    d_lab, d_len = "（还没选好）", 0
                s_attr = (curses.A_REVERSE if xc["field"] == 0
                          and xc["state"] != "running" else curses.A_NORMAL)
                d_attr = (curses.A_REVERSE if xc["field"] == 1
                          and xc["state"] != "running" else curses.A_NORMAL)
                put(2, 0, "源  : ", curses.A_DIM)
                put(2, 6, clip(s_lab, max(10, w - 24)), s_attr, maxcols=w - 8)
                put(3, 0, "目标: ", curses.A_DIM)
                put(3, 6, clip(d_lab, max(10, w - 24)), d_attr, maxcols=w - 8)
                src_kind_lab = {"disk": "整盘", "part": "分区",
                                "image": "镜像"}.get(xc["src_kind"], xc["src_kind"])
                dst_kind_lab = {"disk": "整盘", "part": "分区", "image": "镜像",
                                "vmdk": "VMDK", "vhd": "VHD"}.get(xc["dst_kind"],
                                                                  xc["dst_kind"])
                put(4, 0, f"方式: {src_kind_lab} → {dst_kind_lab}"
                          f"   长度 {dk_fmt_size(xc['total'])}   按扇区顺序逐字节复制")
                pw = max(10, w - 34)
                pct = (xc["done"] / xc["total"]) if xc["total"] else 0.0
                full = int(pw * min(1.0, pct))
                put(6, 0, f"[{'█' * full}{'░' * (pw - full)}] {pct * 100:5.1f}%")
                eta = ""
                if xc["state"] == "running" and xc["speed"] > 0:
                    left = max(0, xc["total"] - xc["done"]) / xc["speed"]
                    eta = f"   剩余 {left:.0f}s"
                put(7, 0, f"{dk_fmt_size(xc['done'])} / {dk_fmt_size(xc['total'])}"
                          f"   速度 {dk_fmt_size(int(xc['speed']))}/s{eta}",
                    maxcols=w - 1)
                if xc["state"] == "running":
                    put(9, 0, "正在复制，别断电。ESC = 停止", curses.A_BOLD)
                elif xc["confirm"]:
                    put(9, 0, "⚠ 再按一次 ENTER 开始复制：目标上的原有数据会被覆盖",
                        curses.A_BOLD | curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(9, 0, "ENTER = 开始（再确认一次）  TAB 切源/目标  D 换盘  P 换分区  S 换类型",
                        curses.A_DIM, maxcols=w - 1)
                if xc["msg"]:
                    put(11, 0, xc["msg"], curses.A_BOLD, maxcols=w - 1)
                put(13, 0, "对应 Symantec GHOST 的 Local：Disk→To Image | Disk→To Disk | Partition→To Image",
                    curses.A_DIM, maxcols=w - 1)
                put(14, 0, "分区复制到分区 = 分区对拷；从镜像/设备复制 = From Image；镜像按顺序还原到目标起点",
                    curses.A_DIM, maxcols=w - 1)
                put(15, 0, "两者大小不一致时的对齐：按目标起点往后写，源多出的部分装不下会先报错拒绝",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0, "ENTER 开始 | ESC 停止/返回 | TAB/D/P/S", curses.A_DIM,
                    maxcols=w - 1)
                put(btn_row, 0, "[Copy]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_SECWIPE:
                sw = SW
                put(0, 0, f"🛡  Root · 磁盘 · {sw['title']}   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"目标: {sw['path']}   {dk_fmt_size(sw['size'])}",
                    maxcols=w - 1)
                put(3, 0, f"范围: {sw['note']}", curses.A_DIM, maxcols=w - 1)
                fill_lab = "全 0（0x00）" if sw["fill"] == "zero" else "随机数据"
                put(4, 0, f"填充: {fill_lab}   （R 切换）   共 {dk_fmt_size(sw['total'])}")
                f0_attr = (curses.A_REVERSE if sw["edit"] == 0
                           and sw["state"] != "running" else curses.A_NORMAL)
                f1_attr = (curses.A_REVERSE if sw["edit"] == 1
                           and sw["state"] != "running" else curses.A_NORMAL)
                put(5, 0, "起始扇区:", curses.A_DIM)
                put(5, text_width("起始扇区:"), f" {sw['start_s']} ", f0_attr, maxcols=16)
                put(5, text_width("起始扇区:") + 17, "结束扇区:", curses.A_DIM)
                put(5, text_width("起始扇区:") + 17 + text_width("结束扇区:"),
                    f" {sw['end_s']} ", f1_attr, maxcols=16)
                pw = max(10, w - 34)
                pct = (sw["done"] / sw["total"]) if sw["total"] else 0.0
                full = int(pw * min(1.0, pct))
                bar = "█" * full + "░" * (pw - full)
                put(6, 0, f"[{bar}] {pct * 100:5.1f}%")
                put(7, 0, f"{dk_fmt_size(sw['done'])} / {dk_fmt_size(sw['total'])}"
                          f"   速度 {dk_fmt_size(int(sw['speed']))}/s"
                          f"{('   剩余 ' + sw_eta()) if sw_eta() else ''}",
                    maxcols=w - 1)
                if sw["state"] == "running":
                    put(9, 0, "正在写盘，别断电、别拔卡。ESC = 停止", curses.A_BOLD)
                elif sw["confirm"]:
                    put(9, 0, "⚠ 再按一次 ENTER 就开写：这些扇区上的数据不可恢复",
                        curses.A_BOLD | curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(9, 0, "ENTER = 开始（会再确认一次）  ESC = 返回  R = 切换填充方式",
                        curses.A_DIM, maxcols=w - 1)
                if sw["msg"]:
                    put(11, 0, sw["msg"], curses.A_BOLD, maxcols=w - 1)
                put(13, 0, "对应 DiskGenius：工具 → 清除扇区数据 / 分区 → 清除空闲空间",
                    curses.A_DIM, maxcols=w - 1)
                put(14, 0, "只写数据区：不重建成新卷、不碰文件系统元数据；"
                           "「空闲」= 分区表里没被任何分区占用的扇区",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0, "ENTER 开始 | ESC 停止/返回 | R 填0↔随机",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Start]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_XFER:
                xf = XFER
                bw = min(88, max(64, w - 6))
                bh = 18
                bx = max(0, (w - bw) // 2)
                by = max(0, (h - bh) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    put(yy, 0, " " * w, curses.A_NORMAL, maxcols=w)
                put(by, bx, "┌" + "─" * (bw - 2) + "┐", curses.A_BOLD, maxcols=bw)
                for yy in range(by + 1, by + bh - 1):
                    put(yy, bx, "│", curses.A_BOLD, maxcols=1)
                    put(yy, bx + bw - 1, "│", curses.A_BOLD, maxcols=1)
                put(by + bh - 1, bx, "└" + "─" * (bw - 2) + "┘", curses.A_BOLD, maxcols=bw)
                kind = "移动" if xf["kind"] == "move" else "复制"
                put(by, bx + 2, f" {kind} · 大文件传输 ",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)
                row = by + 1
                if xf["phase"] == "scan":
                    put(row, bx + 2, f"扫描：{xf['scan_files']} 个 / {human_size(xf['scan_bytes'])}",
                        curses.A_BOLD, maxcols=bw - 4); row += 1
                else:
                    put(row, bx + 2, f"扫描完成：{xf['total_files']} 个 / {human_size(xf['total_bytes'])}",
                        curses.A_BOLD, maxcols=bw - 4); row += 1
                put(row, bx + 2, f"[{kind}]", curses.A_BOLD, maxcols=bw - 4); row += 1
                plab = "▶ 继续" if xf["paused"] else "|| 暂停"
                note = ("已暂停" if xf["paused"] else "扫描中…") if xf["phase"] == "scan" else ""
                put(row, bx + 2,
                    f"[{plab}]   [× 取消]   [最小化窗口（继续操作文件系统）]" + (f"   {note}" if note else ""),
                    curses.A_BOLD, maxcols=bw - 4); row += 1
                pw = max(10, bw - 15)
                pct = 0.0
                if xf["phase"] == "scan":
                    bar = ("·" * (int(time.time() * 4) % pw) + " " * pw)[:pw]
                    put(row, bx + 2, f"[{bar}]", curses.A_DIM, maxcols=bw - 4); row += 1
                else:
                    total = max(1, xf["total_bytes"])
                    pct = min(1.0, xf["done_bytes"] / total) if total > 1 else (
                        xf["done_files"] / max(1, xf["total_files"]))
                    if xf["phase"] == "done":
                        pct = 1.0
                    full = int(pw * pct)
                    put(row, bx + 2, f"[{'█' * full}{'░' * (pw - full)}] {pct * 100:5.1f}%",
                        curses.A_BOLD, maxcols=bw - 4); row += 1
                put(row, bx + 2, f"动画：{xfer_animation(xf['kind'], pct, bw - 16)}",
                    curses.A_BOLD, maxcols=bw - 4); row += 1
                put(row, bx + 2, f"速度：{human_size(xf['speed'])}/s",
                    curses.A_DIM, maxcols=bw - 4); row += 1
                put(row, bx + 2, f"当前：{clip(xf['current'] or '—', bw - 10)}",
                    maxcols=bw - 4); row += 1
                left = max(0, (xf.get("total_bytes", 0) or 0) - xf["done_bytes"])
                put(row, bx + 2,
                    f"总大小：{human_size(xf.get('total_bytes', 0))}   剩余：{human_size(left)}",
                    maxcols=bw - 4); row += 1
                eta = xf.get("eta", 0) or 0
                eta_txt = f"{eta // 60:02d}:{eta % 60:02d}" if eta else "—"
                put(row, bx + 2, f"ETA：{eta_txt}", maxcols=bw - 4); row += 1
                put(row, bx + 2, f"文件：{xf['done_files']} / {xf['total_files'] or '—'}",
                    maxcols=bw - 4); row += 1
                if xf["msg"]:
                    put(row, bx + 2, clip(xf["msg"], bw - 4), curses.A_BOLD,
                        maxcols=bw - 4); row += 1
                if xf["errors"]:
                    put(row, bx + 2, clip("失败: " + xf["errors"][0], bw - 4),
                        curses.A_DIM, maxcols=bw - 4); row += 1
                put(by + bh - 3, bx + 2,
                    "p 暂停/继续   x 取消   m 最小化   ENTER 关闭",
                    curses.A_DIM, maxcols=bw - 4)
                put(by + bh - 2, bx + 2, f"[{kind}]   [||]   [×]   [▁]",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)

            elif mode == MODE_CLAMSCAN:
                cv = CV
                put(0, 0, f"🦠  Edit · 使用 ClamAV 扫描   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                tgt = ", ".join(cv["targets"])
                put(2, 0, f"目标: {tgt}", maxcols=w - 1)
                known = cv["total"] or cv["walked"]
                put(3, 0, f"范围: {known} 个文件 / {dk_fmt_size(cv['bytes'])}"
                          f"{'（只统计前 20 万个）' if cv['trunc'] else ''}",
                    curses.A_DIM, maxcols=w - 1)
                eng = {"clamdscan": "clamdscan（走 clamd 守护进程，快）",
                       "clamscan": "clamscan（每次都要加载病毒库，慢）"}.get(
                    cv["engine"], "没找到 clamscan / clamdscan")
                if cv["engine"] == "clamdscan":
                    mlab = f" · 分批 {cv['chunk'] or 128} 个/批"
                elif cv["engine"] == "clamscan":
                    mlab = " · 流式逐文件（-v）"
                else:
                    mlab = ""
                put(4, 0, f"引擎: {eng}{mlab}", maxcols=w - 1)
                el = (time.time() - cv["t0"]) if cv["t0"] else 0.0
                st = {"prepare": "展开目录中…（ESC = 取消）",
                      "running": "扫描中…（ESC = 停止）", "done": "扫描完成",
                      "stopped": "已停止", "error": "出错",
                      "idle": "待开始"}.get(cv["state"], cv["state"])
                put(5, 0, f"状态: {st}   用时 {el:0.1f}s", curses.A_BOLD, maxcols=w - 1)
                pw = max(10, w - 34)
                if cv["state"] == "prepare":
                    dots = "·" * (int(el * 4) % pw)
                    bar = (dots + " " * pw)[:pw]
                    put(6, 0, f"[{bar}] 准备中")
                    put(7, 0, f"已发现 {cv['walked']} 个文件 / "
                              f"{dk_fmt_size(cv['bytes'])}", maxcols=w - 1)
                else:
                    total = max(1, cv["total"])
                    pct = min(1.0, cv["idx"] / total)
                    full = int(pw * pct)
                    put(6, 0, f"[{'█' * full}{'░' * (pw - full)}] {pct * 100:5.1f}%")
                    if cv["state"] == "running" and el > 0.2 and cv["idx"]:
                        spd = cv["idx"] / el
                        eta = (cv["total"] - cv["idx"]) / spd if spd > 0 else 0
                        extra = f"   {spd:5.1f} 个/s   ETA {int(eta)}s"
                    else:
                        extra = ""
                    put(7, 0, f"{min(cv['idx'], cv['total'])} / {cv['total']} 个文件"
                              f"   感染 {len(cv['found'])}" + extra, maxcols=w - 1)
                if cv["state"] == "running" and cv["batch_n"]:
                    put(8, 0, f"批次 {cv['batch_i']}/{cv['batch_n']}"
                              + (f"   当前批首个: {cv['cur']}" if cv["cur"] else ""),
                        curses.A_DIM, maxcols=w - 1)
                elif cv["cur"]:
                    put(8, 0, f"当前: {cv['cur']}", curses.A_DIM, maxcols=w - 1)
                elif cv["cmd"]:
                    put(8, 0, f"命令: {cv['cmd']}", curses.A_DIM, maxcols=w - 1)
                slots = max(1, btn_row - 11)
                off = max(0, min(max(0, len(cv["found"]) - slots), cv["off"]))
                put(9, 0, f"感染 {len(cv['found'])} 处"
                          + ("（↑↓ 翻看）" if len(cv["found"]) > slots else ""),
                    curses.A_BOLD, maxcols=w - 1)
                for i, (fp, sig) in enumerate(cv["found"][off:off + slots]):
                    put(10 + i, 0, f"  {fp}", curses.A_BOLD,
                        maxcols=max(0, w - 3 - text_width(sig)))
                    put(10 + i, max(0, w - 2 - text_width(sig)), f"[{sig}]",
                        curses.A_DIM, maxcols=text_width(sig) + 2)
                if cv.get("diag"):
                    put(btn_row - 2, 0, f"  ↳ {cv['diag']}", curses.A_DIM,
                        maxcols=w - 1)
                if cv["msg"]:
                    put(btn_row - 1, 0, cv["msg"], curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Stop]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_DISK:
                dk = DK
                put(0, 0, f"🛡  Root · 磁盘 · 磁盘检测（坏块/坏扇区）   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                off_lab = "（没找到块设备）"
                if dk["disks"]:
                    nm, pth, sz = dk["disks"][min(dk["disk_idx"],
                                                  len(dk["disks"]) - 1)]
                    off_lab = (f"{nm}  {pth}  {dk_fmt_size(sz)}   "
                               f"[{dk['disk_idx'] + 1}/{len(dk['disks'])}]")
                put(2, 0, f"磁盘: {off_lab}   D 切换", curses.A_BOLD, maxcols=w - 1)
                if dk["parts"]:
                    nm2, pth2, sz2 = dk["parts"][min(dk["part_idx"],
                                                     len(dk["parts"]) - 1)]
                    plab = (f"{nm2}  {pth2}  {dk_fmt_size(sz2)}   "
                            f"[{dk['part_idx'] + 1}/{len(dk['parts'])}]")
                else:
                    plab = "（无分区）"
                put(3, 0, f"分区: {plab}   P 切换", curses.A_BOLD, maxcols=w - 1)
                st_lab = {"idle": "待扫描", "running": "扫描中",
                          "done": "扫描完成", "stopped": "已停止",
                          "error": "出错"}.get(dk["state"], dk["state"])
                if dk["state"] == "running":
                    span0 = max(1, dk["total"] - dk["rng_start"])
                    pct0 = (dk["off"] - dk["rng_start"]) / span0 * 100
                    extra = (f"  {pct0:.1f}%  {dk_fmt_size(dk['speed'])}/s  "
                             f"{dk_eta(dk)}")
                elif dk["state"] in ("done", "stopped"):
                    extra = (f"  用时 {dk['elapsed']:.2f}s  "
                             f"坏块 {dk['bad']}  已读 {dk_fmt_size(dk['ok'])}")
                else:
                    extra = ""
                rng_lab = ("全盘" if dk["cyl0"] is None
                           else f"柱面 {dk['cyl0']}-{dk['cyl1']}")
                put(4, 0, f"状态: {st_lab}{extra}   范围 {rng_lab}", curses.A_REVERSE
                    if dk["state"] == "error" else curses.A_BOLD, maxcols=w - 1)
                if dk["msg"]:
                    put(5, 0, f"⚠ {dk['msg']}", curses.A_DIM, maxcols=w - 1)

                # ---- 柱面图（方块）+ 图例 ----
                map_top = 6
                map_bottom = btn_row - 4
                map_rows = max(1, map_bottom - map_top)
                legend_w = 22
                map_cols = dk_map_cols(w)
                ncells_layout = max(1, map_rows * map_cols)
                if (dk["state"] in ("idle", "error")
                        and (not dk["cells"] or dk["ncells"] != ncells_layout)):
                    dk["cells"] = [0] * ncells_layout
                    dk["ncells"] = ncells_layout
                cells = dk["cells"]
                nc = len(cells)
                cnt = [0] * 9
                for v in cells:
                    if 0 <= v <= 8:
                        cnt[v] += 1
                n_new, n_fix = cnt[0], cnt[8]
                sel = min(max(0, dk["sel_cell"]), max(0, nc - 1))
                for i in range(nc):
                    r = i // map_cols
                    if r >= map_rows:
                        break
                    v = cells[i]
                    if v == 0:
                        ch, attr = "□", curses.color_pair(55) | curses.A_DIM
                    elif v == 8:
                        ch, attr = "■", curses.color_pair(54) | curses.A_BOLD
                    else:
                        ch, attr = "■", curses.color_pair(46 + v)
                    if i == sel:
                        attr |= curses.A_REVERSE
                    put(map_top + r, i % map_cols, ch, attr, maxcols=1)

                lx = w - legend_w
                # 图例 7 档：名字与色序照 DiskGenius「坏道检测与修复」
                for gi in range(1, 8):
                    put(map_top + gi - 1, lx, f"■ {DK_GRADES[gi]} {cnt[gi]}",
                        curses.color_pair(46 + gi), maxcols=legend_w - 1)
                put(map_top + 7, lx, f"□ 未检测 {n_new}",
                    curses.color_pair(55) | curses.A_DIM, maxcols=legend_w - 1)
                put(map_top + 8, lx, f"■ 已修复 {n_fix}",
                    curses.color_pair(54), maxcols=legend_w - 1)
                put(map_top + 9, lx, f"格数 {nc} 坏块记录 {len(dk['bad_offsets'])}",
                    curses.A_DIM, maxcols=legend_w - 1)

                # ---- 进度条 ----
                total = dk["total"] or 0
                span0 = max(1, total - dk["rng_start"])
                pct = max(0.0, (dk["off"] - dk["rng_start"]) / span0) if total else 0.0
                bar_w = max(10, w - 52)
                filled = int(bar_w * pct)
                bar = "█" * filled + "░" * max(0, bar_w - filled)
                put(btn_row - 3, 0,
                    f"[{bar}] {pct * 100:5.1f}%  {dk_fmt_size(dk['off'])}/"
                    f"{dk_fmt_size(total)}", curses.A_BOLD, maxcols=w - 1)
                # ---- 光标格信息 ----
                span = dk["span"] or 0
                s0 = sel * span
                s1 = min(total, s0 + span) if total else 0
                cv = cells[sel] if nc else 0
                stat_c = DK_GRADES[cv] if 0 <= cv <= 8 else "—"
                put(btn_row - 2, 0,
                    f"柱面 #{sel:06d}  0x{s0:08X}-0x{max(0, s1 - 1):08X}  "
                    f"状态 {stat_c}  （←→↑↓ 移动光标）",
                    curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "D 磁盘 | P 分区 | ENTER 扫描 | R 修复 | L 坏道清单 | "
                    "B 跳坏道 | ESC 停止/退出",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Scan]  [Repair]  [Back]",
                    curses.A_BOLD | curses.A_REVERSE)

                if dk["confirm"]:
                    bad_here = len([1 for (c, _o) in dk["bad_offsets"] if c == sel])
                    for yy in range(max(0, h // 2 - 3), min(btn_row - 4, h // 2 + 3)):
                        put(yy, 0, " " * max(0, w - 1), curses.A_NORMAL, maxcols=w - 1)
                    put(h // 2 - 3, 2, "⚠  修复前确认" + " " * max(0, w - 20),
                        curses.A_REVERSE | curses.A_BOLD, maxcols=w - 1)
                    put(h // 2 - 2, 2,
                        f"将向柱面 #{sel:06d} 记录的 {bad_here} 个坏块写入全零：",
                        curses.A_BOLD, maxcols=w - 1)
                    put(h // 2 - 1, 2, "该范围原有数据会丢失，且不可恢复；其它扇区不动。",
                        curses.A_BOLD, maxcols=w - 1)
                    put(h // 2, 2,
                        "坏块能否被 eMMC 控制器重映射取决于硬件，软件只能试着覆盖一次。",
                        curses.A_DIM, maxcols=w - 1)
                    put(h // 2 + 2, 2, "ENTER 确认修复   |   ESC 取消",
                        curses.A_REVERSE | curses.A_BOLD, maxcols=w - 1)

            elif mode == MODE_PARTMNGR:
                dk = DK
                put(0, 0, f"🛡  Root · 磁盘 · 分区设备管理   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                _nm, dpath, dsz = ("", "", 0)
                if dk["disks"]:
                    _nm, dpath, dsz = dk["disks"][min(dk["disk_idx"],
                                                      len(dk["disks"]) - 1)]
                put(2, 0, f"磁盘: {_nm or '（未选）'}  {dpath}  "
                          f"{dk_fmt_size(dsz)}   [{dk['disk_idx'] + 1}/"
                          f"{max(1, len(dk['disks']))}]   D 切换",
                    curses.A_BOLD, maxcols=w - 1)
                parts = dk["pt_parts"]
                toolp = shutil.which("parted") or ""
                put(3, 0, f"分区表: {dk['pt_label'] or '未识别'}   分区数 {len(parts)}   "
                          f"parted: {'有' if toolp else '未安装'}",
                    curses.A_DIM, maxcols=w - 1)
                put(4, 0, "序号  状态  起始LBA      结束LBA      大小        类型         卷标",
                    curses.A_DIM, maxcols=w - 1)
                max_rows = max(1, (btn_row - 7) - 5)
                PM["sel"] = max(0, min(max(0, len(parts) - 1), PM["sel"]))
                for i, p0 in enumerate(parts[:max_rows]):
                    sel = i == PM["sel"]
                    szb = max(0, (p0["lba1"] - p0["lba0"] + 1)) * 512
                    put(5 + i, 0,
                        f"{p0['num']:>4}  {'活动' if p0.get('boot') else '  '}  "
                        f"{p0['lba0']:>11}  {p0['lba1']:>11}  {dk_fmt_size(szb):>9}  "
                        f"{p0['type'][:12]:<12}  {p0['tag'][:12]}",
                        curses.A_REVERSE if sel else curses.A_NORMAL,
                        maxcols=w - 1)
                if not parts:
                    put(5, 0, "这个磁盘还没有分区（N 创建第一个）",
                        curses.A_DIM, maxcols=w - 1)
                # ---- 容量长条：方块显示每个分区在整盘中的位置与占比 ----
                total_sec = max(1, dsz // 512) if dsz else 1
                bar_w = max(10, w - 2)
                row_bar = btn_row - 6
                cells = [None] * bar_w
                if parts:
                    for i, p0 in enumerate(parts):
                        c0 = int(p0["lba0"] / total_sec * bar_w)
                        c1 = int((p0["lba1"] + 1) / total_sec * bar_w)
                        c0 = max(0, min(bar_w - 1, c0))
                        c1 = max(c0, min(bar_w - 1, c1 - 1))
                        for c in range(c0, c1 + 1):
                            cells[c] = i
                for c in range(bar_w):
                    pi = cells[c]
                    if pi is None:
                        ch, attr = "░", curses.color_pair(55) | curses.A_DIM
                    else:
                        ch, attr = "■", curses.color_pair(41 + (pi % 6))
                    put(row_bar, c, ch, attr, maxcols=1)
                # 图例：色块与长条同色，写分区号/大小/占比，末尾给空闲
                used_bytes = 0
                lx2 = 1
                for i, p0 in enumerate(parts):
                    szb = max(0, (p0["lba1"] - p0["lba0"] + 1)) * 512
                    used_bytes += szb
                    pctb = (szb / dsz * 100) if dsz else 0
                    seg = f"{p0['num']}■ {dk_fmt_size(szb)} {pctb:.0f}%  "
                    if lx2 + text_width(seg) >= w - 1:
                        break
                    put(row_bar + 1, lx2, seg, curses.color_pair(41 + (i % 6)),
                        maxcols=w - lx2 - 1)
                    lx2 += text_width(seg)
                freeb = max(0, dsz - used_bytes) if dsz else 0
                seg = f"░ 空闲 {dk_fmt_size(freeb)} {(freeb / dsz * 100) if dsz else 0:.0f}%"
                if lx2 + text_width(seg) < w - 1:
                    put(row_bar + 1, lx2, seg,
                        curses.color_pair(55) | curses.A_DIM,
                        maxcols=w - lx2 - 1)
                if dk["pt_msg"]:
                    put(btn_row - 3, 0, f"⚠ {dk['pt_msg']}", curses.A_REVERSE,
                        maxcols=w - 1)
                elif PM["pre"]:
                    put(btn_row - 3, 0, f"已选动作: {PM['pre']}（按对应字母执行）",
                        curses.A_DIM, maxcols=w - 1)
                put(btn_row - 2, 0,
                    "N 创建 | A 删除 | R 重命名卷 | S 设置大小 | M 设置MBR | "
                    "F 刷新MBR | T 切换表类型 | ESC 返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0, "[Create] [Delete] [Rename] [Resize] "
                                   "[MBR] [Refresh] [Type] [Back]",
                    curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_PARTFORM:
                put(0, 0, f"🛡  {PF['title']}   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                _nm, dpath, dsz = ("", "", 0)
                if DK["disks"]:
                    _nm, dpath, dsz = DK["disks"][min(DK["disk_idx"],
                                                     len(DK["disks"]) - 1)]
                put(2, 0, f"磁盘: {_nm}  {dpath}  {dk_fmt_size(dsz)}",
                    curses.A_DIM, maxcols=w - 1)
                for i, f0 in enumerate(PF["fields"]):
                    sel = i == PF["sel"]
                    put(4 + i * 2, 0, f"{'>' if sel else ' '} {f0['lab']}",
                        curses.A_BOLD if sel else curses.A_NORMAL, maxcols=w - 1)
                    put_input(5 + i * 2, 2, "", f0["val"],
                              f0["cur"] if sel else -1)
                if PF["note"]:
                    put(4 + len(PF["fields"]) * 2 + 1, 0, f"⚠ {PF['note']}",
                        curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "TAB/↑↓ 换字段 | ←→ HOME END 编辑 | ENTER 执行 | ESC 取消",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[OK]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_PARTEXEC:
                put(0, 0, f"🛡  {PX['desc']}   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                st_txt = {"confirm": "待确认执行", "ok": "执行成功",
                          "fail": "执行失败"}.get(PX["state"], PX["state"])
                put(2, 0, f"状态: {st_txt}", curses.A_BOLD
                    | (curses.A_REVERSE if PX["state"] == "fail" else 0),
                    maxcols=w - 1)
                if PX["warn"]:
                    put(3, 0, f"⚠ {PX['warn']}", curses.A_REVERSE, maxcols=w - 1)
                y0 = 5
                for i, c in enumerate(PX["cmds"]):
                    cmd = " ".join(c)
                    while cmd:
                        put(y0, 2, cmd[:max(10, w - 4)], curses.A_DIM, maxcols=w - 3)
                        cmd = cmd[max(10, w - 4):]
                        y0 += 1
                        if y0 >= btn_row - 3:
                            break
                if y0 < btn_row - 3:
                    y0 += 1
                for ln in PX["out"]:
                    put(y0, 0, ln[:max(10, w - 1)],
                        curses.A_REVERSE if ln.startswith("!") else curses.A_NORMAL,
                        maxcols=w - 1)
                    y0 += 1
                    if y0 > btn_row - 2:
                        break
                if PX["state"] == "confirm":
                    put(btn_row - 1, 0,
                        "写分区表是真的写磁盘，不可撤销；确认后 ENTER 才执行",
                        curses.A_BOLD, maxcols=w - 1)
                    put(btn_row, 0, "[执行 ENTER]  [取消 ESC]",
                        curses.A_BOLD | curses.A_REVERSE)
                else:
                    put(btn_row - 1, 0, "结果见上；磁盘分区已重新读取",
                        curses.A_DIM, maxcols=w - 1)
                    put(btn_row, 0, "[ENTER 返回]  [R 再跑一次]",
                        curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_DISKLIST:
                dk = DK
                put(0, 0, f"🛡  Root · 磁盘 · 坏道清单   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                ents = dk["bad_offsets"]
                put(2, 0, f"共 {len(ents)} 条坏道记录（扫描时读取失败的块，已按柱面归位）",
                    curses.A_BOLD, maxcols=w - 1)
                put(3, 0, "序号   柱面       偏移(LBA)     长度        状态",
                    curses.A_DIM, maxcols=w - 1)
                max_rows = max(1, (btn_row - 2) - 4)
                dk["list_off"] = list_window(dk["list_sel"], len(ents),
                                            max_rows, dk["list_off"])
                off2 = dk["list_off"]
                a, b2 = off2 + 1, min(len(ents), off2 + max_rows)
                if ents:
                    put(3, max(0, w - 12), f"[{a}-{b2}/{len(ents)}]",
                        curses.A_DIM, maxcols=11)
                span = dk["span"] or 1
                for ri in range(a - 1, b2):
                    cell, o = ents[ri]
                    row = 4 + (ri - off2)
                    cur = ri == dk["list_sel"]
                    put(row, 0,
                        f"{ri + 1:>4}   #{cell:06d}  0x{o:08X}  "
                        f"{dk_fmt_size(dk['block']):>9}  损坏",
                        (curses.A_REVERSE if cur else curses.color_pair(48)),
                        maxcols=w - 1)
                if not ents:
                    put(5, 0, "还没有坏道记录：按 ESC 回检测页扫一遍（ENTER）。",
                        curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "↑↓ 选择 | ENTER 跳到该柱面 | PGUP/PGDN HOME/END | ESC 返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Go]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFSLOAD:
                put(0, 0, f"💽  Load image / archive (no mount)   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, "支持: RAW/IMG · VMDK(flat / 稀疏) · VHD(固定) · 文件系统 FAT(读写) / NTFS(读写) / exFAT·ISO9660·ext2-4(只读) · ZIP(读写) · TAR(只读)",
                    curses.A_DIM, maxcols=w - 1)
                put(3, 0, "直接读镜像里的分区表和文件系统，不用 root、不占挂载点；"
                          "FAT/NTFS 可写；exFAT/ISO/ext 只读；ZIP 改完原子重写，TAR 只读", curses.A_DIM, maxcols=w - 1)
                put(4, 0, "qcow2 / VDI 先转换：qemu-img convert -O raw  /  "
                          "VBoxManage clonemedium --format RAW", curses.A_DIM,
                    maxcols=w - 1)
                put(6, 0, "镜像路径（可 TAB 补全）：", curses.A_BOLD)
                put_input(7, 0, "  ", VF["pathbuf"], VF["pathcur"])
                if VF["note"]:
                    put(9, 0, f"⚠ {clip(VF['note'], max(10, w - 2))}",
                        curses.A_REVERSE, maxcols=w - 1)
                if VF.get("img_path") and not VF.get("img"):
                    put(10, 0, f"上次: {VF['img_path']}", curses.A_DIM,
                        maxcols=w - 1)
                put(btn_row - 1, 0,
                    "ENTER 加载 | ESC 返回 | ←→ HOME END BACKSPACE DELETE 编辑",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Load]  [Cancel]",
                    curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFSPICK:
                img = VF.get("img")
                put(0, 0, f"💽  Select partition   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                if img:
                    put(2, 0, f"镜像: {clip(VF['img_path'], max(10, w - 24))}"
                              f"  ·  {img.desc}", curses.A_DIM, maxcols=w - 1)
                    put(3, 0, f"容量: {img.sectors} 扇区（"
                              f"{human_size(img.sectors * 512)}）  ·  分区表 {VF['label']}",
                        curses.A_DIM, maxcols=w - 1)
                put(5, 0, " #  起始LBA      大小          类型              文件系统",
                    curses.A_BOLD, maxcols=w - 1)
                rows = max(1, btn_row - 9)
                if VF["part_sel"] < VF.get("pick_off", 0):
                    VF["pick_off"] = VF["part_sel"]
                if VF["part_sel"] >= VF.get("pick_off", 0) + rows:
                    VF["pick_off"] = VF["part_sel"] - rows + 1
                off = VF.get("pick_off", 0)
                for i, pt in enumerate(VF["parts"][off:off + rows]):
                    idx = off + i
                    attr = curses.A_REVERSE if idx == VF["part_sel"] else curses.A_NORMAL
                    nsec = max(0, pt["lba1"] - pt["lba0"] + 1)
                    fstag = VF.get("probe", {}).get(pt["num"], "—")
                    line = (f"{pt['num']:>2}  {pt['lba0']:>10}  {human_size(nsec * 512):>12}"
                            f"  {clip(str(pt['type']), 16):<16}  {fstag}")
                    put(6 + i, 0, clip(line, max(10, w - 1)), attr)
                if VF["msg"]:
                    put(btn_row - 2, 0, f"⚠ {clip(VF['msg'], max(10, w - 4))}",
                        curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0, "↑↓选择 ENTER进入文件系统 ESC卸载返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Mount]  [Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFS:
                fs = VF.get("fs")
                info = fs.statfs() if fs else {}
                isarc = bool(VF.get("arc"))
                put(0, 0, f"{'📦' if isarc else '💽'}  {os.path.basename(VF['img_path'])}"
                          f"  ▸  {info.get('type', '?')}   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                if isarc:
                    put(2, 0, clip(f"压缩包: {VF['img_path']}  ·  "
                                   f"{str(VF.get('arc', '')).upper()}", max(10, w - 1)),
                        curses.A_DIM, maxcols=w - 1)
                    line3 = (f"内容: {info.get('files', 0)} 个文件  ·  解压后 "
                             f"{human_size(info.get('total', 0))}  ·  "
                             f"{'可写' if info.get('writable') else '只读'}")
                else:
                    img = VF.get("img")
                    kindtxt = img.desc if img else ""
                    put(2, 0, clip(f"镜像: {VF['img_path']}  ·  {kindtxt}",
                                   max(10, w - 1)), curses.A_DIM, maxcols=w - 1)
                    pt = VF.get("part") or {}
                    free = info.get("free", -1)
                    freetxt = "未知" if free is None or free < 0 else human_size(free)
                    line3 = (f"分区 #{pt.get('num', '?')}  {pt.get('type', '')} @LBA "
                             f"{pt.get('lba0', 0)}  ·  卷标 {info.get('label', '')}  ·  簇 "
                             f"{human_size(info.get('cluster', 0))}  ·  空闲 {freetxt}  ·  "
                             f"{'可写' if info.get('writable') else '只读'}")
                put(3, 0, clip(line3, max(10, w - 1)), curses.A_DIM, maxcols=w - 1)
                put(4, 0, clip(f"位置: {vf_path_str()}    （i 看详情）", max(10, w - 1)),
                    curses.A_BOLD, maxcols=w - 1)
                put(5, 0, "-" * (w - 1))
                rows = max(1, btn_row - 8)
                VF["page"] = rows
                if VF["sel"] < VF["off"]:
                    VF["off"] = VF["sel"]
                if VF["sel"] >= VF["off"] + rows:
                    VF["off"] = VF["sel"] - rows + 1
                shown = 0
                for i, ent in enumerate(VF["entries"][VF["off"]:VF["off"] + rows]):
                    idx = VF["off"] + i
                    attr = curses.A_REVERSE if idx == VF["sel"] else curses.A_NORMAL
                    icon = icon_cell(file_icon(ent["name"], ent["is_dir"], False))
                    flag = "D" if ent["is_dir"] else ""
                    a = ent.get("attr") or 0
                    if a & 0x01:
                        flag += "R"
                    if a & 0x02:
                        flag += "H"
                    if a & 0x04:
                        flag += "S"
                    if not ent["is_dir"]:
                        flag += "A"
                    mark = "■ " if idx in VF["selected"] else "  "
                    head = f"{mark}{icon} {ent['name']}"
                    if ent["is_dir"]:
                        head += "/"
                    wsize = 9
                    wdate = 12
                    wflag = 5
                    inner = max(6, w - 1 - wsize - wdate - wflag - 2)
                    put(6 + i, 0, clip(head, inner), attr, maxcols=inner)
                    cx = w - 1 - wsize - wdate - wflag
                    if ent["is_dir"]:
                        szt = "<DIR>"
                    else:
                        szt = human_size(ent["size"])
                    put(6 + i, cx, szt.rjust(wsize - 1), attr)
                    cx += wsize
                    ts = ent.get("mtime") or 0
                    dt = time.strftime("%Y-%m-%d", time.localtime(ts)) if ts else "—"
                    put(6 + i, cx, dt.rjust(wdate - 1), attr)
                    cx += wdate
                    put(6 + i, cx, flag.ljust(4), attr)
                    shown += 1
                if not VF["entries"]:
                    put(7, 1, "（空文件夹）" if not VF["msg"] else "", curses.A_DIM)
                msg = VF["msg"]
                if msg:
                    put(btn_row - 2, 0, f"⚠ {clip(msg, max(10, w - 4))}",
                        curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(btn_row - 2, 0,
                        "F文件菜单 空格勾选 ENTER进目录 e编辑 n新文件 m新夹 "
                        "t文本文档 k公文包 v名片 r改名 d删除 x导出 p导入 u关闭",
                        curses.A_DIM, maxcols=w - 1)
                _clip = VF.get("clip") or {}
                _cn = ""
                if _clip.get("items"):
                    _cn = ("   📋 " + ("剪切" if _clip.get("mode") == "cut" else "复制")
                           + f" {len(_clip['items'])} 项")
                put(btn_row - 1, 0,
                    f"↑↓移动 PGUP/PGDN翻页  ESC上一级  {len(VF['entries'])} 项{_cn}",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[File]  [Close]  [Edit]  [Export]",
                    curses.A_BOLD | curses.A_REVERSE)
                if XFER.get("active") and XFER.get("minimized"):
                    k = "移动" if XFER["kind"] == "move" else "复制"
                    pct = (XFER["done_bytes"] / max(1, XFER["total_bytes"])) * 100 \
                        if XFER.get("total_bytes") else 0
                    put(btn_row, 0, " " * max(1, w - 1), curses.A_NORMAL)
                    put(btn_row, 0,
                        f"📦 {k}后台 {pct:.0f}%  {human_size(XFER['speed'])}/s  F8 查看",
                        curses.A_BOLD | curses.A_REVERSE, maxcols=w - 1)

            elif mode == MODE_VFSMENU:
                fs = VF.get("fs")
                items = VF_FILE_MENU
                bw = min(72, max(42, w - 2))
                bh = len(items) + 4
                bx = max(0, (w - bw) // 2)
                by = 1
                for yy in range(by, min(h - 1, by + bh)):
                    put(yy, 0, " " * w, curses.A_NORMAL, maxcols=w)
                put(by, bx, "┌" + "─" * (bw - 2) + "┐", curses.A_BOLD, maxcols=bw)
                for yy in range(by + 1, by + bh - 1):
                    put(yy, bx, "│", curses.A_BOLD, maxcols=1)
                    put(yy, bx + bw - 1, "│", curses.A_BOLD, maxcols=1)
                put(by + bh - 1, bx, "└" + "─" * (bw - 2) + "┘", curses.A_BOLD, maxcols=bw)
                put(by, bx + 2, " File · 虚拟文件系统 ",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)
                put(by + 1, bx + 2, clip(vf_path_str(), bw - 4),
                    curses.A_DIM, maxcols=bw - 4)
                VF["menu_sel"] = max(0, min(VF["menu_sel"], len(items) - 1))
                for i, (label, act) in enumerate(items):
                    yy = by + 2 + i
                    if yy >= by + bh - 1:
                        break
                    sel = i == VF["menu_sel"]
                    put(yy, bx + 2, clip(label, bw - 4),
                        curses.A_REVERSE if sel else curses.A_NORMAL,
                        maxcols=bw - 4)
                put(by + bh - 2, bx + 2, "↑↓ 选择   ENTER 执行   ESC 返回",
                    curses.A_DIM, maxcols=bw - 4)

            elif mode == MODE_VFSAUDIO:
                vfa_draw()

            elif mode == MODE_VFSPROPS:
                p = VF.get("prop") or {}
                put(0, 0, f"⚙  属性 · 虚拟文件系统   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                _pp = vf_path_str().rstrip("/")
                put(2, 0, clip(f"位置: {_pp}/{p.get('name', '')}",
                               max(10, w - 1)), curses.A_DIM, maxcols=w - 1)
                put(3, 0, f"名称: {p.get('name', '')}   类型: "
                          f"{'文件夹' if p.get('is_dir') else '文件'}", curses.A_BOLD,
                    maxcols=w - 1)
                if p.get("is_dir"):
                    szt = "<DIR>"
                else:
                    szt = human_size(p.get("size", 0))
                ts = p.get("mtime") or 0
                dt = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(ts)) if ts else "—"
                put(4, 0, f"大小: {szt}   修改时间: {dt}", maxcols=w - 1)
                a = int(p.get("attr") or 0)
                flags = ("D " if p.get("is_dir") else "  ") +                         ("R " if a & 0x01 else "- ") +                         ("H " if a & 0x02 else "- ") +                         ("S " if a & 0x04 else "- ") +                         ("A" if a & 0x20 else "-")
                put(5, 0, f"属性: 0x{a:02X}   [{flags}]", curses.A_BOLD, maxcols=w - 1)
                put(7, 0, "R=只读  H=隐藏  S=系统  A=存档", curses.A_DIM, maxcols=w - 1)
                put(8, 0, "按 R / H / S / A 切换，ENTER 保存，ESC 取消", curses.A_BOLD,
                    maxcols=w - 1)
                if not p.get("can"):
                    put(10, 0, clip("当前文件系统不能写属性：" +
                                    (p.get("note") or "只读显示"), w - 1),
                        curses.A_REVERSE, maxcols=w - 1)
                if VF.get("msg"):
                    put(btn_row - 2, 0, clip(f"⚠ {VF['msg']}", w - 1),
                        curses.A_REVERSE, maxcols=w - 1)
                put(btn_row, 0, "[Save]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFSOPEN:
                e = VF.get("openent") or {}
                put(0, 0, f"🚀  打开方式 · 临时解压后写回   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                _pp = vf_path_str().rstrip("/")
                put(2, 0, clip(f"文件: {_pp}/{e.get('name', '')}"
                               f"   {human_size(e.get('size', 0))}", w - 1),
                    curses.A_DIM, maxcols=w - 1)
                put(3, 0, clip(VF.get("open_note", ""), w - 1), curses.A_DIM,
                    maxcols=w - 1)
                put(5, 0, "程序命令（{file} = 临时文件）：", curses.A_BOLD)
                put_input(6, 0, "  ", VF.get("openbuf", ""), VF.get("opencur", 0))
                put(8, 0, "例: nano {file}   /   mpv {file}   /   /data/data/com.termux/files/usr/bin/xx {file}",
                    curses.A_DIM, maxcols=w - 1)
                if VF.get("msg"):
                    put(btn_row - 2, 0, f"⚠ {clip(VF['msg'], w - 1)}",
                        curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0, "ENTER 运行（等程序退出后写回） | ESC 取消",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Run]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFSNAME:
                put(0, 0, f"✎  {VF['nametitle']}   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, clip(f"位置: {vf_path_str()}", max(10, w - 1)),
                    curses.A_DIM, maxcols=w - 1)
                put(5, 0, "名字（空=取消）：", curses.A_BOLD)
                put_input(6, 0, "  ", VF["namebuf"], VF["namecur"])
                if VF["msg"]:
                    put(8, 0, f"⚠ {clip(VF['msg'], max(10, w - 4))}",
                        curses.A_REVERSE, maxcols=w - 1)
                if VF["namekind"] == "rename":
                    put(9, 0, f"原名: {VF['nameraw']}（输入框是空的，直接写新名字）",
                        curses.A_DIM, maxcols=w - 1)
                if VF["namekind"] == "import":
                    put(9, 0, "提示：文件名用本机文件的名字，同名会直接覆盖镜像里的那个",
                        curses.A_DIM, maxcols=w - 1)
                put(btn_row - 1, 0, "ENTER 执行 | ESC 取消",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[OK]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_VFSVIEW:
                put(0, 0, f"📄  {clip(VF['view_title'], max(10, w - 16))}"
                          f"{'  [HEX]' if VF['view_bin'] else ''}   {VERSION}",
                    curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, clip(f"位置: {vf_path_str()}/{VF['view_title']}  ·  "
                               f"{len(VF['view'])} 行", max(10, w - 1)),
                    curses.A_DIM, maxcols=w - 1)
                rows = max(1, btn_row - 5)
                VF["page"] = rows
                if VF["view_off"] > max(0, len(VF["view"]) - 1):
                    VF["view_off"] = max(0, len(VF["view"]) - 1)
                for i in range(rows):
                    li = VF["view_off"] + i
                    if li >= len(VF["view"]):
                        break
                    attr = curses.A_NORMAL
                    if VF["view_bin"]:
                        attr = curses.A_DIM
                    put(4 + i, 0, clip(VF["view"][li].replace("\t", "    "),
                                       max(10, w - 1)), attr, maxcols=w - 1)
                put(btn_row - 1, 0,
                    f"↑↓滚动 PGUP/PGDN翻页 第 {VF['view_off'] + 1}/"
                    f"{max(1, len(VF['view']))} 行  ESC返回",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Back]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_RENAME:
                put(0, 0, f"✎  Rename   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"所在目录: {os.path.dirname(rename_target.rstrip('/')) or '/'}",
                    curses.A_DIM, maxcols=w - 1)
                put(3, 0, f"当前名字: {os.path.basename(rename_target.rstrip('/'))}",
                    curses.A_BOLD, maxcols=w - 1)
                put(5, 0, "新名字（只写文件名，空=取消）:", curses.A_BOLD)
                put_input(6, 0, "  ", rename_buf, rename_cur)
                if rename_note:
                    put(8, 0, f"⚠ {rename_note}", curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "ENTER 保存 | ESC 取消 | ←→ HOME END BACKSPACE DELETE 编辑",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Rename]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_MKDIR:
                put(0, 0, f"📁  New folder   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"当前位置: {current_pwd}", curses.A_DIM, maxcols=w - 1)
                put(5, 0, "文件夹名（可用 a/b 一次建多级，空=取消）:", curses.A_BOLD)
                put_input(6, 0, "  ", mkdir_buf, mkdir_cur)
                if mkdir_note:
                    put(8, 0, f"⚠ {mkdir_note}", curses.A_REVERSE, maxcols=w - 1)
                put(btn_row - 1, 0,
                    "ENTER 创建 | ESC 取消 | ←→ HOME END BACKSPACE DELETE 编辑",
                    curses.A_DIM, maxcols=w - 1)
                put(btn_row, 0, "[Create]  [Cancel]", curses.A_BOLD | curses.A_REVERSE)

            elif mode == MODE_FOLDOPTS:
                put(0, 0, f"⚙  Folder display options   {VERSION}", curses.A_BOLD)
                put(1, 0, "-" * (w - 1))
                put(2, 0, f"PWD: {current_pwd}", curses.A_DIM, maxcols=w - 1)
                lab_w = max(text_width(lab) for (_k, lab, _t) in FOLDOPTS)
                val_w = max(text_width(foldopt_value_text(k, t))
                            for (k, _l, t) in FOLDOPTS)
                y = 4
                for i, (key, lab, kind) in enumerate(FOLDOPTS):
                    attr = curses.A_REVERSE if i == foldopts_idx else curses.A_NORMAL
                    cur = ">" if i == foldopts_idx else " "
                    val = foldopt_value_text(key, kind)
                    pad = lab_w - text_width(lab) + 2
                    put(y, 0, f"{cur} {lab}{' ' * pad}{val.rjust(val_w)}", attr,
                        maxcols=w - 2)
                    y += 1
                attr = curses.A_REVERSE if foldopts_idx == len(FOLDOPTS) else curses.A_NORMAL
                put(y, 0, f"{'>' if foldopts_idx == len(FOLDOPTS) else ' '} 恢复默认显示选项",
                    attr)
                y += 2
                put(y, 0, "这些是“怎么看”，不是“怎么改”：只影响列表里的显示与排序",
                    curses.A_DIM, maxcols=w - 1)
                if foldopts_note:
                    put(btn_row - 1, 0, foldopts_note, curses.A_REVERSE, maxcols=w - 1)
                else:
                    put(btn_row - 1, 0,
                        "↑↓ 选择 | ENTER/SPACE 切换 | ←→ 切换排序 | r 恢复默认 | ESC 返回")
                put(btn_row, 0, "[Back]  [Reset]", curses.A_BOLD | curses.A_REVERSE)

            # ---- 小弹窗：浮在列表页之上，底下列表仍然可见 ----
            if mode == MODE_TOOLDLG:
                nf = len(TD["fields"])
                bw = min(82, max(52, w - 8))
                bh = 6 + nf * 2
                bx = max(0, (w - bw) // 2)
                by = max(1, (h - bh) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    if bx > 0:
                        put(yy, 0, " " * bx, curses.A_NORMAL, maxcols=bx)
                    put(yy, bx, " " * max(1, bw), curses.A_NORMAL, maxcols=bw)
                    if bx + bw < w:
                        put(yy, bx + bw, " " * (w - bx - bw), curses.A_NORMAL,
                            maxcols=w - bx - bw)
                put(by, bx, "┌" + "─" * (bw - 2) + "┐", curses.A_BOLD, maxcols=bw)
                for yy in range(by + 1, by + bh - 1):
                    put(yy, bx, "│", curses.A_BOLD, maxcols=1)
                    put(yy, bx + bw - 1, "│", curses.A_BOLD, maxcols=1)
                put(by + bh - 1, bx, "└" + "─" * (bw - 2) + "┘", curses.A_BOLD,
                    maxcols=bw)
                put(by, bx + 2, f" {TD['title']} ",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)
                for i, f0 in enumerate(TD["fields"]):
                    sel = i == TD["sel"]
                    put(by + 2 + i * 2, bx + 2,
                        f"{'>' if sel else ' '} {f0['lab']}",
                        curses.A_BOLD if sel else curses.A_DIM, maxcols=bw - 4)
                    put_input(by + 3 + i * 2, bx + 4, "", f0["val"],
                              f0["cur"] if sel else -1)
                if TD["note"]:
                    put(by + bh - 3, bx + 2, f"⚠ {TD['note']}",
                        curses.A_REVERSE, maxcols=bw - 4)
                put(by + bh - 2, bx + 2, TD["hint"][:bw - 4], curses.A_DIM,
                    maxcols=bw - 4)
                put(by + bh - 1, bx + 2, "[启动 ENTER]   [取消 ESC]",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)

            elif mode == MODE_TOOLPICK:
                isdir = TP["kind"] == "dir"
                bw = min(96, max(60, w - 4))
                bh = min(h - 3, 26)
                bx = max(0, (w - bw) // 2)
                by = max(1, (h - bh) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    if bx > 0:
                        put(yy, 0, " " * bx, curses.A_NORMAL, maxcols=bx)
                    put(yy, bx, " " * max(1, bw), curses.A_NORMAL, maxcols=bw)
                    if bx + bw < w:
                        put(yy, bx + bw, " " * (w - bx - bw), curses.A_NORMAL,
                            maxcols=w - bx - bw)
                put(by, bx, "┌" + "─" * (bw - 2) + "┐", curses.A_BOLD, maxcols=bw)
                for yy in range(by + 1, by + bh - 1):
                    put(yy, bx, "│", curses.A_BOLD, maxcols=1)
                    put(yy, bx + bw - 1, "│", curses.A_BOLD, maxcols=1)
                put(by + bh - 1, bx, "└" + "─" * (bw - 2) + "┘", curses.A_BOLD,
                    maxcols=bw)
                put(by, bx + 2,
                    " 搜索程序（可执行文件） " if not isdir else " 浏览文件夹 ",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)
                rows_n = max(1, bh - 7)
                if isdir:
                    put(by + 1, bx + 2, f"当前: {TP['path']}", curses.A_DIM,
                        maxcols=bw - 4)
                    items = [("✔", "选用此目录")] + tp_dirs()
                    total = len(items)
                    if TP["sel"] > total - 1:
                        TP["sel"] = max(0, total - 1)
                    off = list_window(TP["sel"], total, rows_n, 0)
                    for di in range(min(rows_n, total - off)):
                        ri = off + di
                        cur = ">" if ri == TP["sel"] else " "
                        if ri == 0:
                            txt = f"{cur} {ri + 1}. ✔  选用此目录"
                        else:
                            nm, fp = items[ri]
                            txt = f"{cur} {ri + 1}. 📁 {nm}/"
                        put(by + 3 + di, bx + 2, txt,
                            curses.A_REVERSE if ri == TP["sel"] else curses.A_NORMAL,
                            maxcols=bw - 4)
                    put(by + bh - 2, bx + 2,
                        "↑↓ 选择 | ENTER 第1行=用该目录, 其他=进目录 | BS 上级 | ESC 返回",
                        curses.A_DIM, maxcols=bw - 4)
                else:
                    progs = tp_progs()
                    total = len(progs) + 1        # 第 0 行是 "不选，手动输入"
                    if TP["sel"] > total - 1:
                        TP["sel"] = max(0, total - 1)
                    put(by + 1, bx + 2, f"筛选（共 {len(system_programs())} 个可执行，"
                                        f"命中 {len(progs)} 个，Ctrl+F 重扫）",
                        curses.A_DIM, maxcols=bw - 4)
                    put_input(by + 2, bx + 2, "  ", TP["filter"], TP["cur"])
                    off = list_window(TP["sel"], total, rows_n, 0)
                    for di in range(min(rows_n, total - off)):
                        ri = off + di
                        cur = ">" if ri == TP["sel"] else " "
                        if ri == 0:
                            txt = f"{cur} 1. （不选，手写在上面）"
                        else:
                            nm, full = progs[ri - 1]
                            txt = f"{cur} {ri + 1}. {nm}  {full}"
                        put(by + 3 + di, bx + 2, txt,
                            curses.A_REVERSE if ri == TP["sel"] else curses.A_NORMAL,
                            maxcols=bw - 4)
                    put(by + bh - 2, bx + 2,
                        "↑↓ 选择 | 输入即筛选 | ENTER 采用 | ESC 返回弹窗",
                        curses.A_DIM, maxcols=bw - 4)
                if TP["msg"]:
                    put(by + bh - 3, bx + 2, TP["msg"], curses.A_REVERSE,
                        maxcols=bw - 4)
                put(by + bh - 1, bx + 2,
                    "[Use]   [Cancel]" if not isdir else "[Use dir]   [Cancel]",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)

            elif mode == MODE_SERVICES:
                nsv = len(SV["items"])
                bw = min(90, max(60, w - 10))
                bh = min(h - 2, max(8, nsv + 8))
                bx = max(0, (w - bw) // 2)
                by = max(1, (h - bh) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    if bx > 0:
                        put(yy, 0, " " * bx, curses.A_NORMAL, maxcols=bx)
                    put(yy, bx, " " * max(1, bw), curses.A_NORMAL, maxcols=bw)
                    if bx + bw < w:
                        put(yy, bx + bw, " " * (w - bx - bw), curses.A_NORMAL,
                            maxcols=w - bx - bw)
                put(by, bx, "┌" + "─" * (bw - 2) + "┐", curses.A_BOLD, maxcols=bw)
                for yy in range(by + 1, by + bh - 1):
                    put(yy, bx, "│", curses.A_BOLD, maxcols=1)
                    put(yy, bx + bw - 1, "│", curses.A_BOLD, maxcols=1)
                put(by + bh - 1, bx, "└" + "─" * (bw - 2) + "┘", curses.A_BOLD,
                    maxcols=bw)
                put(by, bx + 2, " 运行中的服务 ",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)
                put(by + 1, bx + 2, "名称                 PID      地址 / URL",
                    curses.A_DIM, maxcols=bw - 4)
                for i, it in enumerate(SV["items"][:max(1, bh - 7)]):
                    alive = it["proc"].poll() is None
                    nm = it["name"][:18]
                    pad = max(0, 19 - text_width(nm))
                    put(by + 2 + i, bx + 2,
                        f"{nm}{' ' * pad} {it['pid']:>7}  {it['url']}",
                        curses.A_REVERSE if i == SV["sel"]
                        else (curses.A_NORMAL if alive else curses.A_DIM),
                        maxcols=bw - 4)
                if not SV["items"]:
                    put(by + 2, bx + 2,
                        "还没有启动服务（Tools → 启动 GoTTY / File Browser）",
                        curses.A_DIM, maxcols=bw - 4)
                if SV["msg"]:
                    put(by + bh - 3, bx + 2, SV["msg"][:bw - 4], curses.A_BOLD,
                        maxcols=bw - 4)
                put(by + bh - 2, bx + 2,
                    "↑↓ 选择 | X 停止该项 | R 清理已退出的 | ESC 关闭",
                    curses.A_DIM, maxcols=bw - 4)
                put(by + bh - 1, bx + 2, "[Stop]   [Close]",
                    curses.A_BOLD | curses.A_REVERSE, maxcols=bw - 4)


            stdscr.refresh()
            dirty = False

        # ---- shred 生成器推进（无按键也继续跑）----
        if mode == MODE_SHREDDING:
            if current_global_idx >= total_file_count:
                stdscr.erase()
                put(0, 0, "🎉 All shred tasks finished!", curses.A_BOLD)
                put(2, 0, f"Total shredded files: {total_file_count}")
                put(4, 0, "Press any key back to directory browser")
                stdscr.refresh()
                while key_reader.read_one() is None:
                    time.sleep(0.03)
                search_mode = False
                search_keyword = ""
                search_matches = []
                mode = MODE_LIST
                rescan_directory()
                continue
            if current_file_generator is None:
                current_file_generator = shred_single_file(
                    total_file_list[current_global_idx], passes=PREFS["passes"])
            try:
                current_file_pct, current_file_status = next(current_file_generator)
                dirty = True
            except StopIteration:
                current_global_idx += 1
                current_file_generator = None
                current_file_pct = 0
                current_file_status = "Waiting next file"
                dirty = True

        key = key_reader.read_one()
        if key is None:
            if mode == MODE_VFSAUDIO and VFA.get("active"):
                if vfa_tick():
                    nowp = time.time()
                    if nowp - float(VFA.get("painted", 0.0)) >= 0.12:
                        VFA["painted"] = nowp
                        dirty = True
            if XFER["phase"] != XFER.get("_seen"):
                XFER["_seen"] = XFER["phase"]
                dirty = True
            if XFER["active"]:
                if mode in (MODE_XFER, MODE_LIST) and XFER.get("minimized"):
                    if time.time() - XFER.get("painted", 0.0) >= 0.12:
                        XFER["painted"] = time.time()
                        dirty = True
                elif mode == MODE_XFER and time.time() - XFER.get("painted", 0.0) >= 0.12:
                    XFER["painted"] = time.time()
                    dirty = True
            elif not XFER.get("notified"):
                XFER["notified"] = True
                if XFER.get("msg"):
                    set_status(XFER["msg"] + (f"  [F8 查看]" if mode == MODE_LIST else ""))
                if XFER.get("kind") == "move":
                    clip_items = []
                    clip_mode = ""
                if (mode == MODE_LIST
                        and XFER.get("dest", "").rstrip("/") == current_pwd.rstrip("/")):
                    rescan_directory()
                dirty = True
            if mode == MODE_XCOPY:
                st_now = XC["state"]
                if st_now == "running" or st_now != XC.get("_seen_state"):
                    XC["_seen_state"] = st_now
                    if st_now == "stopped" and XC["msg"].startswith("正在停止"):
                        XC["msg"] = f"已停止（复制到 {dk_fmt_size(XC['done'])}）"
                    dirty = True
            if mode == MODE_SECWIPE:
                st_now = SW["state"]
                # 写盘时逐帧刷；状态 running→done/stopped/error 也要重画最后一帧
                if st_now == "running" or st_now != SW.get("_seen_state"):
                    SW["_seen_state"] = st_now
                    if st_now == "stopped" and SW["msg"].startswith("正在停止"):
                        SW["msg"] = f"已停止（写入 {dk_fmt_size(SW['done'])}）"
                    dirty = True
            if mode == MODE_CLAMSCAN:
                st_now = CV["state"]
                now_paint = time.time()
                # 扫描在跑时最多 8 帧/秒重画：6000+ 文件全速重画在 Termux 上会把界面拖死
                if (st_now != CV.get("_seen")
                        or (st_now in ("running", "prepare")
                            and now_paint - CV.get("painted", 0.0) >= 0.12)):
                    CV["painted"] = now_paint
                    CV["_seen"] = st_now
                    if st_now == "stopped" and CV["msg"].startswith("正在停止"):
                        CV["msg"] = f"已停止（感染 {len(CV['found'])} 处）"
                    dirty = True
            if mode == MODE_DISK:
                st_now = DK["state"]
                # 扫描在跑就按帧刷新；状态刚变（running→done/stopped）也要重画一次，
                # 否则最后一帧会停在"扫描中 24.0%"这种旧画面上。
                if st_now == "running" or st_now != DK.get("_seen_state"):
                    DK["_seen_state"] = st_now
                    if st_now == "stopped" and DK["msg"].startswith("正在停止"):
                        DK["msg"] = "已停止（ENTER 可重扫）"
                    dirty = True
            time.sleep(0.03)
            continue

        # ---- 鼠标 / 触屏 ----
        if isinstance(key, tuple) and key[0] == "MOUSE":
            _, btn, mx, my, pressed = key
            mx -= 1
            my -= 1
            # 一次点击 = 按下 + 抬起两个事件。动作只认按下，否则会"点一下算两下"
            # （复选框被切两次等于没切、菜单开两次、按钮连点两次）。
            # 滚轮（64..67，含 Shift 滚轮 68..71）没有单独的抬起，照旧处理。
            if not pressed:   # 抬手事件（含滚轮的 "m"）一律丢掉
                continue

            # ---- 选择菜单（补全候选 / 历史匹配）：滚轮移动，点击即确认 ----
            if mode == MODE_PICK or (mode == MODE_CMDLINE and cmd_search_mode):
                is_pick = (mode == MODE_PICK)
                items = pick_items if is_pick else \
                    [(hist_list[i], hist_list[i]) for i in cmd_search_matches]
                title = pick_title if is_pick else "历史反向搜索"
                sel = pick_sel if is_pick else cmd_search_sel
                top, left, boxw, shown, off = pick_geo(title, items, sel)
                if btn in (64, 65):
                    if items:
                        step = -1 if btn == 64 else 1
                        newsel = max(0, min(len(items) - 1, sel + step))
                        if is_pick:
                            pick_sel = newsel
                        else:
                            cmd_search_sel = newsel
                            cmd_search_pos = cmd_search_matches[newsel]
                            cmd_buffer = hist_list[cmd_search_pos]
                            cmd_cur = len(cmd_buffer)
                    dirty = True
                    continue
                if btn & 3 == 0:
                    idx = my - (top + 3) + off
                    if 0 <= idx < len(items) and left <= mx <= left + boxw - 1:
                        if is_pick:
                            pick_sel = idx
                            label, val = pick_items[idx]
                            if pick_ctx == "complete":
                                cmd_buffer = pick_prefix + val
                                cmd_cur = len(cmd_buffer)
                                cmd_note = f"已选: {label}"
                            pick_items = []
                            mode = MODE_CMDLINE
                        else:
                            cmd_search_sel = idx
                            cmd_search_pos = cmd_search_matches[idx]
                            cmd_buffer = hist_list[cmd_search_pos]
                            cmd_cur = len(cmd_buffer)
                            cmd_hist_idx = cmd_search_pos
                            cmd_search_mode = False
                            cmd_note = "已选历史命令，可编辑后再 ENTER 执行"
                        dirty = True
                    continue

            if btn == 64:
                if mode == MODE_CMDLINE and hist_list:
                    # 命令行里滚轮也当历史翻页
                    if cmd_hist_idx >= len(hist_list):
                        cmd_draft = cmd_buffer
                    if cmd_hist_idx > 0:
                        cmd_hist_idx -= 1
                        cmd_buffer = hist_list[cmd_hist_idx]
                        cmd_cur = len(cmd_buffer)
                    dirty = True
                else:
                    cursor_idx = max(0, cursor_idx - 1)
                    _scroll_to(cursor_idx)
                continue
            if btn == 65:
                if mode == MODE_CMDLINE and hist_list:
                    if cmd_hist_idx < len(hist_list) - 1:
                        cmd_hist_idx += 1
                        cmd_buffer = hist_list[cmd_hist_idx]
                        cmd_cur = len(cmd_buffer)
                    elif cmd_hist_idx >= len(hist_list) - 1:
                        cmd_hist_idx = len(hist_list)
                        cmd_buffer = cmd_draft
                        cmd_cur = len(cmd_buffer)
                    dirty = True
                else:
                    cursor_idx = min(len(scan_entries) - 1, cursor_idx + 1)
                    _scroll_to(cursor_idx)
                continue

            if mode == MODE_FIND_RES:
                h, _ = stdscr.getmaxyx()
                max_lines = max(1, (h - 1) - 4)
                off = find_window(max_lines)
                if btn in (64, 65):
                    step = -1 if btn == 64 else 1
                    if find_hits:
                        find_sel = max(0, min(len(find_hits) - 1, find_sel + step))
                    dirty = True
                    continue
                if btn & 3 == 0:
                    ri = off + (my - 3)
                    if 0 <= ri < len(find_hits):
                        find_sel = ri
                        goto_find_hit(find_hits[ri])
                    dirty = True
                    continue

            if mode == MODE_PROPS_EDIT:
                if btn in (64, 65):
                    step = 1 if btn == 65 else -1
                    prop_edit_idx = max(0, min(len(PROP_FIELDS) - 1, prop_edit_idx + step))
                    dirty = True
                    continue
                if btn & 3 == 0:
                    row = my - 4
                    if 0 <= row < len(PROP_FIELDS):
                        prop_edit_idx = row
                        dirty = True
                    else:
                        mode = MODE_PROPS
                        prop_msg = ""
                        refresh_props()
                        dirty = True
                    continue

            if mode in (MODE_PROPS, MODE_HELP):
                h, _ = stdscr.getmaxyx()
                max_lines = max(1, (h - 1) - 4)
                if mode == MODE_PROPS and btn in (64, 65) and len(prop_text) > max_lines:
                    step = 1 if btn == 65 else -1
                    prop_off = max(0, min(max(0, len(prop_text) - 1), prop_off + step))
                    dirty = True
                    continue
                if btn & 3 == 0:
                    if mode == MODE_PROPS:
                        mode = MODE_LIST
                        prop_off = 0
                    else:
                        mode = MODE_LIST
                    dirty = True
                    continue

            if mode == MODE_FIND:
                if btn & 3 == 0:
                    mode = MODE_LIST
                    find_query = ""
                    find_cur = len(find_query)
                    find_note = ""
                    dirty = True
                continue

            if mode == MODE_ABOUT:
                h, _ = stdscr.getmaxyx()
                if my >= h - 2:
                    mode = MODE_LIST
                    dirty = True
                continue

            if mode == MODE_ROOT:
                dk = DK
                lvl0 = list(DK_TREE.keys())
                subs = list(DK_TREE.get(lvl0[max(0, min(dk["root_sel"],
                                                       len(lvl0) - 1))], {}).keys())
                cur1 = subs[max(0, min(dk["root_sub"], len(subs) - 1))] if subs else ""
                items = (DK_TREE.get(lvl0[max(0, min(dk["root_sel"],
                                                  len(lvl0) - 1))], {})
                         .get(cur1, []) or [])
                if my >= 3 and mx < 18:
                    if my - 3 < len(lvl0):
                        dk["root_sel"] = my - 3
                        dk["root_sub"] = 0
                        dk["root_item"] = 0
                        dk["root_level"] = 0
                elif my >= 3 and 20 <= mx < 44:
                    if my - 3 < len(subs):
                        dk["root_sub"] = my - 3
                        dk["root_item"] = 0
                        dk["root_level"] = 1
                elif my >= 3 and mx >= 46:
                    if my - 3 < len(items):
                        dk["root_item"] = my - 3
                        dk["root_level"] = 2
                elif my >= 3 and mx >= 18:
                    dk["root_level"] = min(1, dk["root_level"])
                dirty = True
                continue

            if mode == MODE_DISK:
                dk = DK
                if dk["confirm"]:
                    continue
                cells = dk["cells"]
                map_cols = dk_map_cols(w)
                if btn in (64, 65):
                    step = map_cols if btn == 65 else -map_cols
                    dk["sel_cell"] = max(0, min(max(0, len(cells) - 1),
                                                dk["sel_cell"] + step))
                    dirty = True
                    continue
                if my == h - 1:
                    seg = w // 3
                    if mx < seg:
                        dk_start_scan()
                    elif mx < seg * 2:
                        cur2 = dk["sel_cell"]
                        if [1 for (c, _o) in dk["bad_offsets"] if c == cur2]:
                            dk["confirm"] = True
                        else:
                            dk["msg"] = "这个柱面没有坏块记录（先 ENTER 扫一遍）"
                    else:
                        mode = MODE_ROOT
                    dirty = True
                    continue
                if 6 <= my <= btn_row - 4 and mx < map_cols and cells:
                    idx = (my - 6) * map_cols + mx
                    if idx < len(cells):
                        dk["sel_cell"] = idx
                    dirty = True
                    continue

            if mode == MODE_PARTMNGR:
                dk = DK
                npart = len(dk["pt_parts"])
                if my == h - 1:
                    seg = w // 8
                    acts = ["create", "delete", "rename", "resize",
                            "mbr", "refresh", "label", ""]
                    ai = min(7, mx // max(1, seg))
                    if acts[ai]:
                        part_dispatch(acts[ai])
                    else:
                        mode = MODE_ROOT
                elif 5 <= my < 5 + max(1, (btn_row - 7) - 5) and npart:
                    ri = my - 5
                    if 0 <= ri < npart:
                        PM["sel"] = ri
                        dk["pt_msg"] = ""
                dirty = True
                continue

            if mode == MODE_PARTEXEC:
                if my == h - 1:
                    if PX["state"] == "confirm":
                        px_run()
                    else:
                        mode = PX["back"] or MODE_PARTMNGR
                elif PX["state"] != "confirm" and my == h - 2:
                    mode = PX["back"] or MODE_PARTMNGR
                dirty = True
                continue

            if mode == MODE_PARTFORM:
                continue

            if mode == MODE_DISKLIST:
                dk = DK
                ents = dk["bad_offsets"]
                if my >= 4 and my < btn_row - 1 and ents:
                    ri = dk["list_off"] + (my - 4)
                    if 0 <= ri < len(ents):
                        dk["list_sel"] = ri
                        dk["sel_cell"] = ents[ri][0]
                        dk["msg"] = f"已跳到柱面 #{ents[ri][0]:06d}"
                        mode = MODE_DISK
                elif my == h - 1:
                    mode = MODE_DISK
                dirty = True
                continue

            if mode == MODE_APPBROWSE:
                h, w = stdscr.getmaxyx()
                max_rows = max(1, (h - 1) - 6)
                off = list_window(ab_sel, len(ab_entries), max_rows, ab_off)
                if btn in (64, 65):
                    step = -1 if btn == 64 else 1
                    ab_sel = max(0, min(max(0, len(ab_entries) - 1), ab_sel + step))
                    ab_prefix = ""
                    dirty = True
                    continue
                if my == h - 1:
                    seg = w // 3
                    if mx < seg:
                        app_browse_enter()
                    elif mx < seg * 2:
                        app_browse_up()
                    else:
                        mode = MODE_OPENWITH
                    dirty = True
                elif my >= 5:
                    ri = off + (my - 5)
                    if 0 <= ri < len(ab_entries):
                        ab_sel = ri
                        app_browse_enter()
                    dirty = True
                continue

            if mode == MODE_OPENSEARCH:
                h, w = stdscr.getmaxyx()
                progs = filtered_programs()
                max_rows = max(1, (h - 1) - 7)
                off = list_window(ow_prog_sel, len(progs), max_rows, os_off)
                if btn in (64, 65):
                    step = -1 if btn == 64 else 1
                    ow_prog_sel = max(0, min(max(0, len(progs) - 1),
                                             ow_prog_sel + step))
                    dirty = True
                    continue
                if my == h - 1:
                    if mx < w // 2:
                        run_searched_program()
                    else:
                        mode = MODE_OPENWITH
                    dirty = True
                elif my >= 6:
                    ri = off + (my - 6)
                    if 0 <= ri < len(progs):
                        ow_prog_sel = ri
                        run_searched_program()
                    dirty = True
                continue

            if mode == MODE_OPENWITH:
                h, w = stdscr.getmaxyx()
                if btn in (64, 65):
                    step = -1 if btn == 64 else 1
                    ow_sel = max(0, min(max(0, len(ow_items) - 1), ow_sel + step))
                    dirty = True
                    continue
                if my == h - 1:
                    if mx < w // 2:
                        run_open_with()
                    else:
                        mode = MODE_LIST
                        set_status("已取消打开方式")
                    dirty = True
                elif my >= 5:
                    max_rows = max(1, (h - 1) - 7)
                    off = list_window(ow_sel, len(ow_items), max_rows, ow_off)
                    idx = off + (my - 5)
                    if 0 <= idx < len(ow_items):
                        ow_sel = idx
                        run_open_with(idx)
                    dirty = True
                continue

            if mode == MODE_TABNAME:
                h, w = stdscr.getmaxyx()
                if my == h - 1:
                    if mx < w // 2:
                        apply_tab_rename()
                    else:
                        mode = MODE_LIST
                        set_status("已取消重命名")
                    dirty = True
                continue

            if mode == MODE_FOLDOPTS:
                h, w = stdscr.getmaxyx()
                if my == h - 1:
                    if mx < w // 2:
                        mode = MODE_LIST
                        save_prefs()
                    else:
                        foldopts_reset()
                    dirty = True
                else:
                    idx = my - 4
                    if 0 <= idx < len(FOLDOPTS):
                        foldopts_idx = idx
                        key_name, _lab, kind = FOLDOPTS[idx]
                        foldopt_toggle(key_name, kind, 1)
                    elif idx == len(FOLDOPTS):
                        foldopts_reset()
                    dirty = True
                continue

            if mode in (MODE_CONFIG, MODE_CONFIG_EDIT):
                h, w = stdscr.getmaxyx()
                if my == h - 1:
                    if mx < w // 2:
                        mode = MODE_LIST
                        cfg_note = ""
                    else:
                        reload_prefs_from_disk()
                        cfg_note = "已从磁盘重载"
                    dirty = True
                elif 3 <= my <= 3 + len(CONFIG_KEYS) - 1 and mode == MODE_CONFIG:
                    cfg_cursor = max(0, min(len(CONFIG_KEYS) - 1, my - 3))
                    cfg_note = ""
                    dirty = True
                continue

            if mode in (MODE_PREFS, MODE_PREFS_EDIT):
                h, w = stdscr.getmaxyx()
                if my == h - 1:
                    if mx < w // 2:
                        mode = MODE_LIST
                        status_msg = ""
                    else:
                        PREFS.update(dict(DEFAULT_PREFS))
                        USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                        save_prefs()
                        settings_note = "已恢复默认设置"
                    dirty = True
                elif 3 <= my <= 9 and mode == MODE_PREFS:
                    prefs_cursor = max(0, min(7, my - 3))
                    settings_note = ""
                    dirty = True
                continue

            if mode == MODE_MENU:
                h, w = stdscr.getmaxyx()
                btn_row_guess = h - 1
                boxes = menu_hit_boxes()
                if my == 0:
                    hit = None
                    for i, (x1, x2, _t) in enumerate(boxes):
                        if x1 <= mx <= x2:
                            hit = i
                            break
                    if hit is None:
                        mode = MODE_LIST
                    else:
                        menu_idx = hit
                        menu_sel = 0
                    dirty = True
                    continue
                items = menu_entries(menu_idx)
                lbl_w = max(text_width(lbl) for (lbl, _hk, _a) in items)
                hk_w = max(len(hk) for (_lbl, hk, _a) in items)
                box_w = lbl_w + hk_w + 6
                bx0 = min(boxes[menu_idx][0], max(0, w - box_w - 1))
                if 3 <= my <= 3 + min(len(items), btn_row_guess - 4) - 1 and mx >= bx0:
                    act = items[my - 3][2]
                    if act == "quit":
                        return
                    mode = MODE_LIST
                    menu_action(act)
                    continue
                mode = MODE_LIST
                dirty = True
                continue

            if mode == MODE_XFER:
                h, w = stdscr.getmaxyx()
                bw = min(88, max(64, w - 6))
                bx = max(0, (w - bw) // 2)
                by = max(0, (h - 18) // 2)
                xf = XFER
                if btn & 3 == 0:
                    for (x1, x2, yy, act) in xfer_button_boxes(
                            bx, by, bw, xf["phase"], xf["paused"], xf["kind"]):
                        if my != yy or not (x1 <= mx <= x2):
                            continue
                        if act == "pause":
                            if xf["phase"] not in ("done", "cancelled", "error"):
                                xf["paused"] = not xf["paused"]
                                xf["msg"] = "已暂停" if xf["paused"] else "继续"
                        elif act == "cancel":
                            if xf["active"]:
                                xf["cancel"] = True
                                xf["paused"] = False
                                xf["msg"] = "正在取消…（当前文件写完就停）"
                            else:
                                mode = MODE_LIST
                                rescan_directory()
                        elif act == "minimize":
                            xf["minimized"] = True
                            mode = MODE_LIST
                            set_status(f"📦 {('移动' if xf['kind'] == 'move' else '复制')}转到后台，"
                                       f"继续操作文件系统；F8 查看进度")
                        dirty = True
                        break
                continue

            if mode in (MODE_VFS, MODE_VFSMENU, MODE_VFSPROPS,
                        MODE_VFSOPEN, MODE_VFSNAME, MODE_VFSVIEW, MODE_VFSAUDIO):
                h, w = stdscr.getmaxyx()
                btn_row = h - 1
                if not (btn & 3 == 0):
                    continue
                if mode == MODE_VFSAUDIO:
                    vfa_click(mx, my, btn, h, w)
                    continue
                if mode == MODE_VFSMENU:
                    bw = min(72, max(42, w - 2))
                    bx = max(0, (w - bw) // 2)
                    by = 1
                    if by + 2 <= my < by + 2 + len(VF_FILE_MENU):
                        idx = my - (by + 2)
                        if bx + 2 <= mx <= bx + bw - 2:
                            VF["menu_sel"] = idx
                            _lab, act = VF_FILE_MENU[idx]
                            vf_menu_action(act)
                    else:
                        mode = MODE_VFS
                    dirty = True
                    continue
                if mode == MODE_VFS:
                    if my == btn_row:
                        for (x1, x2, act) in ((0, 5, "file"), (8, 14, "close"),
                                              (17, 22, "edit"), (25, 32, "export")):
                            if x1 <= mx <= x2:
                                ent = vf_current_entry()
                                if act == "file":
                                    vf_menu_open()
                                elif act == "close":
                                    vf_close()
                                    mode = MODE_LIST
                                elif act == "edit" and ent:
                                    vf_edit(ent)
                                elif act == "export" and ent:
                                    vf_export(ent)
                                dirty = True
                                break
                        continue
                    rows = max(1, VF.get("page", 10))
                    if 6 <= my < 6 + rows:
                        idx = VF["off"] + (my - 6)
                        if 0 <= idx < len(VF["entries"]):
                            VF["sel"] = idx
                            if idx in VF["selected"]:
                                VF["selected"].discard(idx)
                            else:
                                VF["selected"].add(idx)
                            VF["msg"] = f"已勾选 {len(VF['selected'])} 项"
                            dirty = True
                    continue
                if mode in (MODE_VFSPROPS, MODE_VFSOPEN):
                    if my == btn_row:
                        if mx < w // 2:
                            if mode == MODE_VFSPROPS:
                                vf_props_apply()
                            else:
                                vf_openwith_apply()
                        else:
                            mode = MODE_VFS
                            VF["msg"] = ""
                        dirty = True
                    continue
                if mode == MODE_VFSVIEW:
                    if my == btn_row:
                        mode = MODE_VFS
                        dirty = True
                    continue
                if mode == MODE_VFSNAME:
                    if my == btn_row:
                        if mx < w // 2:
                            vf_name_apply()
                        else:
                            mode = MODE_VFS
                            VF["msg"] = ""
                        dirty = True
                    continue

            if mode == MODE_LIST:
                h, w = stdscr.getmaxyx()
                btn_row = h - 1
                if (XFER.get("active") and XFER.get("minimized")
                        and my == btn_row):
                    XFER["minimized"] = False
                    mode = MODE_XFER
                    dirty = True
                    continue
                rendered_buttons = []
                bx = 0
                gap = 2
                for (bname, action) in btn_defs:
                    b_len = len(bname)
                    rendered_buttons.append({"name": bname, "action": action,
                                             "x1": bx, "x2": bx + b_len - 1})
                    bx += b_len + gap

                if my == 0:
                    hit = None
                    for i, (x1, x2, _t) in enumerate(menu_hit_boxes()):
                        if x1 <= mx <= x2:
                            hit = i
                            break
                    if hit is not None:
                        open_menu(hit)
                    continue

                if my == btn_row - 2:
                    if not pressed:      # 只认按下，避免抬手事件重复触发
                        continue
                    hit_tab = None
                    for (x1, x2, ti, kind) in tab_boxes:
                        if x1 <= mx <= x2:
                            hit_tab = (ti, kind)
                            break
                    if hit_tab:
                        ti, kind = hit_tab
                        if btn in (2, 3):        # 右键：切标签并换色彩标记
                            switch_tab(ti)
                            tab_cycle_color(1)
                        elif kind == "close":
                            close_specific_tab(ti)
                        else:
                            switch_tab(ti)
                    elif mx > (tab_boxes[-1][1] if tab_boxes else 0):
                        new_tab()
                    continue

                if my == btn_row:
                    for rb in rendered_buttons:
                        if rb["x1"] <= mx <= rb["x2"]:
                            action = rb["action"]
                            if action == "quit":
                                return
                            elif action == "sel_all":
                                selected_set.clear()
                                for i, e in enumerate(original_scan_entries):
                                    if not e.get("is_parent_link"):
                                        selected_set.add(i)
                                set_status(f"已全选 {len(selected_set)} 项")
                            elif action == "clear_sel":
                                selected_set.clear()
                                set_status("已清空选择")
                            elif action == "confirm":
                                if not selected_set:
                                    set_status("未选中任何项，无法进入预览")
                                else:
                                    all_selected_entries = [
                                        original_scan_entries[i] for i in sorted(selected_set)
                                        if not original_scan_entries[i].get("is_parent_link")]
                                    mode = MODE_PREVIEW
                                    dirty = True
                            break
                elif not search_mode:
                    dl = my - 2
                    max_lines = btn_row - 4
                    if max_lines < 1:
                        max_lines = 1
                    if 0 <= dl < max_lines:
                        ci = view_offset + dl
                        if 0 <= ci < len(scan_entries):
                            cursor_idx = ci
                            if ci in selected_set:
                                selected_set.discard(ci)
                            else:
                                selected_set.add(ci)
                            dirty = True
            continue

        # ---- 列表页键盘 ----
        if mode == MODE_MENU:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                dirty = True
            elif key in ("LEFT", "ALT_LEFT"):
                menu_idx = (menu_idx - 1) % len(MENUS)
                menu_sel = 0
                dirty = True
            elif key in ("RIGHT", "ALT_RIGHT"):
                menu_idx = (menu_idx + 1) % len(MENUS)
                menu_sel = 0
                dirty = True
            elif key == "UP":
                menu_sel = max(0, menu_sel - 1)
                dirty = True
            elif key == "DOWN":
                menu_sel = min(len(menu_entries(menu_idx)) - 1, menu_sel + 1)
                dirty = True
            elif key == "ENTER":
                act = menu_entries(menu_idx)[menu_sel][2]
                if act == "quit":
                    if VF.get("fs") or VF.get("img"):
                        vf_close(quiet=True)
                    return
                mode = MODE_LIST
                menu_action(act)
                continue
            elif key in ("ALT_F", "ALT_E", "ALT_V", "ALT_W", "ALT_D", "ALT_H"):
                open_menu({"ALT_F": 0, "ALT_E": 1, "ALT_V": 2,
                           "ALT_W": 4, "ALT_D": 5, "ALT_H": 6}[key])
            elif key == "\t":
                menu_idx = (menu_idx + 1) % len(MENUS)
                menu_sel = 0
                dirty = True

        if key == "F8" and XFER.get("active"):
            XFER["minimized"] = False
            mode = MODE_XFER
            dirty = True
            continue

        if mode == MODE_LIST:
            if search_mode:
                search_matches = compute_search_matches(search_keyword)
                dirty = True
                if key == "ESC":
                    search_mode = False
                elif key == "ENTER":
                    search_mode = False
                    if search_matches:
                        current_match_idx = 0
                        goto_next_match()
                elif key == "BACKSPACE":
                    search_keyword = search_keyword[:-1]
                else:
                    search_keyword += key
                continue

            # ---- 菜单栏与标签页快捷键 ----
            if key in ("ALT_F", "ALT_E", "ALT_V", "ALT_W", "ALT_H", "ALT_D"):
                open_menu({"ALT_F": 0, "ALT_E": 1, "ALT_V": 2,
                           "ALT_W": 4, "ALT_H": 6, "ALT_D": 5}[key])
                continue
            if key == "m":
                open_menu(0)
                continue
            if key == "\x14":          # Ctrl+T 新建标签页
                new_tab()
                continue
            if key == "\x17":          # Ctrl+W 关闭当前标签页
                close_tab()
                continue
            if key == "\x02":          # Ctrl+B 下一个标签页
                next_tab()
                continue
            if isinstance(key, str) and key.startswith("ALT_") and len(key) == 5 \
                    and key[4].isdigit():
                idx = int(key[4]) - 1
                if 0 <= idx < len(tabs):
                    switch_tab(idx)
                continue

            # ---- 文件管理快捷键（Ctrl/Alt 组合）----
            if key == "\x03":          # Ctrl+C 复制
                clipboard_mark("copy")
                continue
            if key == "\x18":          # Ctrl+X 剪切
                clipboard_mark("cut")
                continue
            if key == "\x16":          # Ctrl+V 粘贴
                clipboard_paste()
                continue
            if key == "\x06":          # Ctrl+F 搜索
                mode = MODE_FIND
                find_query = ""
                find_cur = len(find_query)
                find_note = ""
                dirty = True
                continue
            if key == "BACKSPACE":       # 退格 = 直接粉碎（仍走两级确认）
                shred_from_selection()
                continue
            if key == "F5":
                smart_refresh()
                continue
            if key == "ALT_O":
                run_default_open()
                continue
            if key == "ALT_R":
                open_openwith()
                continue
            if key == "ALT_T":
                open_tab_rename()
                continue
            if key == "ALT_C":
                tab_cycle_color(1)
                continue
            if key in ("ALT_LEFT", "ALT_BS"):
                nav_jump(-1)
                continue
            if key == "ALT_RIGHT":
                nav_jump(1)
                continue
            if key == "ALT_ENTER":
                open_props()
                continue
            if key == "F2":
                open_quick_rename()
                continue
            if key == "\x0e":         # Ctrl+N（Termux 上 Ctrl+Shift+N 与 Ctrl+N 同码）
                open_new_folder()
                continue
            if key == "SHIFT_DELETE":  # Shift+Delete：不覆写、彻底删除
                delete_from_selection()
                continue
            if key == "?":
                mode = MODE_HELP
                dirty = True
                continue


            if key == '/':
                search_mode = True
                dirty = True
            elif key == "UP":
                cursor_idx = max(0, cursor_idx - 1)
                _scroll_to(cursor_idx)
            elif key == "DOWN":
                cursor_idx = min(len(scan_entries) - 1, cursor_idx + 1)
                _scroll_to(cursor_idx)
            elif key == ' ':
                if scan_entries:
                    if cursor_idx in selected_set:
                        selected_set.discard(cursor_idx)
                    else:
                        selected_set.add(cursor_idx)
                    dirty = True
            elif key == "ENTER":
                if not scan_entries:
                    continue
                ce = scan_entries[cursor_idx]
                if ce.get("is_parent_link") or ce["is_dir"]:
                    # 镂空检测后再进入
                    safe_enter_dir(ce["path"])
                else:
                    p = ce["path"]
                    if not os.path.isfile(p):
                        set_status(f"文件不存在或已被删除: {p}")
                        continue
                    if not selected_set:
                        selected_set.add(cursor_idx)
                    all_selected_entries = [
                        original_scan_entries[i] for i in sorted(selected_set)
                        if not original_scan_entries[i].get("is_parent_link", False)]
                    if not all_selected_entries:
                        set_status("没有可处理的选中项")
                        continue
                    mode = MODE_PREVIEW
                    dirty = True
            elif key == 'q':
                if VF.get("fs") or VF.get("img"):
                    vf_close(quiet=True)
                return
            elif key == ':':
                mode = MODE_CMDLINE
                cmd_buffer = ""
                cmd_cur = len(cmd_buffer)
                cmd_error = ""
                cmd_note = ""
                cmd_search_mode = False
                cmd_search_q = ""
                cmd_search_pos = None
                cmd_hist_idx = len(hist_list)
                cmd_draft = ""
                dirty = True
            elif key == 'n':
                goto_next_match()
            elif key == 'N':
                goto_prev_match()

        # ---- 命令行（含 shell history ↑↓ 调取：内存 + 家目录文件合并）----
        elif mode == MODE_PICK:
            if key == "UP":
                if pick_sel > 0:
                    pick_sel -= 1
                    dirty = True
            elif key == "DOWN":
                if pick_sel < len(pick_items) - 1:
                    pick_sel += 1
                    dirty = True
            elif key == "\t":
                # 连按 Tab 就在候选里往下走，避免手快误确认
                if pick_items:
                    pick_sel = (pick_sel + 1) % len(pick_items)
                    dirty = True
            elif key == "ENTER":
                if pick_items:
                    label, val = pick_items[pick_sel]
                    if pick_ctx == "complete":
                        cmd_buffer = pick_prefix + val
                        cmd_cur = len(cmd_buffer)
                        cmd_note = f"已选: {label}"
                    elif pick_ctx == "tab":
                        switch_tab(int(val))
                    pick_items = []
                    mode = MODE_CMDLINE
                    dirty = True
            elif key == "ESC":
                pick_items = []
                cmd_note = "已取消选择（命令行内容保留）"
                mode = MODE_CMDLINE
                dirty = True

        elif mode == MODE_CMDLINE:
            # ===== Ctrl+R 反向搜索（bash 式增量查找历史 + 菜单选择）=====
            if key == "\x12":
                if not hist_list:
                    cmd_note = "历史为空，无法反向搜索"
                    dirty = True
                    continue
                if cmd_search_mode and cmd_search_matches:
                    # 已在搜索态：Ctrl+R = 选中下一条更旧的匹配
                    cmd_search_sel = min(len(cmd_search_matches) - 1, cmd_search_sel + 1)
                    cmd_search_pos = cmd_search_matches[cmd_search_sel]
                    cmd_buffer = hist_list[cmd_search_pos]
                    cmd_cur = len(cmd_buffer)
                    dirty = True
                    continue
                if not cmd_search_mode:
                    cmd_search_mode = True
                    cmd_search_q = ""
                cmd_search_matches = search_hist_all(hist_list, cmd_search_q)
                cmd_search_sel = 0
                if cmd_search_matches:
                    cmd_search_pos = cmd_search_matches[0]
                    cmd_buffer = hist_list[cmd_search_pos]
                    cmd_cur = len(cmd_buffer)
                    cmd_note = ""
                else:
                    cmd_note = ("还没有历史命令，先执行几条 :cd / :select 之类的命令"
                                if not cmd_search_q else f"无匹配: {cmd_search_q}")
                dirty = True
                continue

            # ===== 搜索态：输入 / 退格 / 方向键选菜单 / 回车确认 / ESC 退出 =====
            if cmd_search_mode:
                if key == "ESC":
                    cmd_search_mode = False
                    cmd_note = "已退出搜索，内容保留（再按 ESC 才取消命令）"
                    dirty = True
                    continue
                if key in ("UP", "DOWN"):
                    if cmd_search_matches:
                        step = -1 if key == "UP" else 1
                        cmd_search_sel = max(0, min(len(cmd_search_matches) - 1,
                                                    cmd_search_sel + step))
                        cmd_search_pos = cmd_search_matches[cmd_search_sel]
                        cmd_buffer = hist_list[cmd_search_pos]
                        cmd_cur = len(cmd_buffer)
                    else:
                        cmd_note = f"无匹配: {cmd_search_q}"
                    dirty = True
                    continue
                if key == "BACKSPACE" or (isinstance(key, str) and len(key) == 1
                                          and key not in ("\t", "\x12")):
                    if key == "BACKSPACE":
                        cmd_search_q = cmd_search_q[:-1]
                    else:
                        cmd_search_q += key
                    cmd_search_matches = search_hist_all(hist_list, cmd_search_q)
                    cmd_search_sel = 0
                    if cmd_search_matches:
                        cmd_search_pos = cmd_search_matches[0]
                        cmd_buffer = hist_list[cmd_search_pos]
                        cmd_cur = len(cmd_buffer)
                        cmd_note = ""
                    else:
                        cmd_note = (f"无匹配: {cmd_search_q}" if cmd_search_q
                                    else "输入关键词开始搜索")
                    dirty = True
                    continue
                if key == "ENTER":
                    if cmd_search_matches:
                        cmd_search_pos = cmd_search_matches[cmd_search_sel]
                        cmd_buffer = hist_list[cmd_search_pos]
                        cmd_cur = len(cmd_buffer)
                        cmd_hist_idx = cmd_search_pos
                    cmd_search_mode = False
                    cmd_note = "已选历史命令，可编辑后再 ENTER 执行"
                    dirty = True
                    continue
                # 其它键（Tab 等）：退出搜索，交给正常逻辑
                cmd_search_mode = False
                dirty = True

            # ===== Tab 补全 =====
            if key == "\t":
                do_complete()
                continue

            if key == "ESC":
                mode = MODE_LIST
                cmd_buffer = ""
                cmd_cur = len(cmd_buffer)
                cmd_error = ""
                cmd_note = ""
                cmd_search_mode = False
                cmd_hist_idx = len(hist_list)
                cmd_draft = ""
                dirty = True
            elif key == "UP":
                # 上翻历史：第一次离开当前输入时先暂存草稿
                if hist_list:
                    if cmd_hist_idx >= len(hist_list):
                        cmd_draft = cmd_buffer
                    if cmd_hist_idx > 0:
                        cmd_hist_idx -= 1
                        cmd_buffer = hist_list[cmd_hist_idx]
                        cmd_cur = len(cmd_buffer)
                    dirty = True
            elif key == "DOWN":
                # 下翻历史：越过末尾回到草稿
                if hist_list:
                    if cmd_hist_idx < len(hist_list) - 1:
                        cmd_hist_idx += 1
                        cmd_buffer = hist_list[cmd_hist_idx]
                        cmd_cur = len(cmd_buffer)
                    elif cmd_hist_idx >= len(hist_list) - 1:
                        cmd_hist_idx = len(hist_list)
                        cmd_buffer = cmd_draft
                        cmd_cur = len(cmd_buffer)
                    dirty = True
            elif key == "ENTER":
                raw_cmd = cmd_buffer.strip()
                parts = raw_cmd.split(maxsplit=1)
                cmd_error = ""
                skip_record = False      # :hist 之类不写进历史
                stay_cmdline = False     # 执行完仍留在命令行（不被弹回列表）
                if not parts:
                    mode = MODE_LIST
                    dirty = True
                    continue
                cmd = parts[0]
                cmd_l = cmd.lower()   # 命令关键字大小写不敏感
                rest = parts[1] if len(parts) >= 2 else ""
                if cmd_l == "cd":
                    arg = rest.strip()
                    if not arg:
                        cmd_error = "cd 需要路径参数，例如 :cd /sdcard"
                    elif arg == "-":
                        if os.path.isdir(old_pwd):
                            tmp = current_pwd
                            current_pwd = old_pwd
                            old_pwd = tmp
                            status_msg = ""
                            rescan_directory()
                        else:
                            cmd_error = f"上一路径已不存在: {old_pwd}"
                    else:
                        target = os.path.abspath(os.path.join(current_pwd, arg))
                        if not os.path.exists(target):
                            cmd_error = f"路径不存在: {target}"
                        elif not os.path.isdir(target):
                            cmd_error = f"目标不是文件夹: {target}"
                        else:
                            try:
                                os.listdir(target)
                            except PermissionError:
                                cmd_error = f"无权限访问: {target}"
                            except OSError as e:
                                cmd_error = f"无法访问: {target}（{getattr(e, 'strerror', None) or e}）"
                            else:
                                old_pwd = current_pwd
                                current_pwd = target
                                status_msg = ""
                                rescan_directory()
                elif cmd_l == "select":
                    arg = rest.strip()
                    if arg == "":
                        if scan_entries and 0 <= cursor_idx < len(scan_entries):
                            ent = scan_entries[cursor_idx]
                            if not ent.get("is_parent_link"):
                                if cursor_idx in selected_set:
                                    selected_set.discard(cursor_idx)
                                else:
                                    selected_set.add(cursor_idx)
                                dirty = True
                    elif arg == "!":
                        select_invert()
                    elif arg == "clear":
                        selected_set.clear()
                        dirty = True
                        set_status("已清空选择")
                    else:
                        hit, msg = select_multi_condition(arg)
                        cmd_error = "" if hit > 0 else "没有条目符合条件"
                        set_status(msg if hit > 0 else "0 项匹配")
                elif cmd_l.startswith("about:"):
                    # 火狐式入口：:about:preferences / :about:config / :about:about
                    target = cmd_l.split(":", 1)[1].strip()
                    if target in ("config",):
                        mode = MODE_CONFIG
                        cfg_cursor = 0
                        cfg_note = ""
                    elif target in ("preferences", "prefs", "settings", "set"):
                        mode = MODE_PREFS
                        prefs_cursor = 0
                        settings_note = ""
                    elif target in ("about", "info", "version", ""):
                        mode = MODE_ABOUT
                    else:
                        cmd_error = (f"about:{target} 不存在，可用: "
                                     "about:preferences / about:config / about:about")
                    dirty = True
                elif cmd_l in ("root", "disk", "badblocks", "sectors"):
                    DK["root_level"] = 1
                    DK["root_sub"] = 0
                    if not DK["disks"]:
                        dk_scan_disks()
                    mode = MODE_ROOT
                    dirty = True
                elif cmd_l in ("about", "info"):
                    mode = MODE_ABOUT
                    dirty = True
                elif cmd_l in ("preferences", "prefs", "settings", "set"):
                    mode = MODE_PREFS
                    prefs_cursor = 0
                    settings_note = ""
                    dirty = True
                elif cmd_l in ("hist", "r", "hist-search"):
                    # 不依赖 Ctrl+R 的入口：手机上点不到 Ctrl 也能用
                    if not hist_list:
                        cmd_error = f"历史为空（{HISTORY_FILE}）"
                    else:
                        cmd_search_mode = True
                        cmd_search_q = rest.strip()
                        cmd_search_matches = search_hist_all(hist_list, cmd_search_q)
                        cmd_search_sel = 0
                        if cmd_search_matches:
                            cmd_search_pos = cmd_search_matches[0]
                            cmd_buffer = hist_list[cmd_search_pos]
                            cmd_cur = len(cmd_buffer)
                            cmd_note = "继续输入关键词收窄 · ↑↓ 选 · ENTER 确认"
                        else:
                            cmd_search_q += ""
                            cmd_note = f"无匹配: {cmd_search_q}，继续输入试试"
                            cmd_buffer = ""
                            cmd_cur = len(cmd_buffer)
                    skip_record = True
                    stay_cmdline = True
                    dirty = True
                elif cmd_l in ("find", "search"):
                    # 手机上 Alt / Ctrl 不灵时的等价入口
                    find_query = rest.strip()
                    find_cur = len(find_query)
                    if not find_query:
                        cmd_error = "find 需要关键词，例如 :find deep"
                    else:
                        run_find()
                        mode = MODE_FIND_RES
                elif cmd_l in ("tab", "tabs"):
                    arg = (rest or "").strip().lower()
                    if arg in ("", "list"):
                        open_pick("标签页", [(f"{i + 1}. {tab_title(i)}"
                                              f"{'  ←当前' if i == tab_idx else ''}", i)
                                             for i in range(len(tabs))], "tab", "")
                    elif arg in ("new", "n", "+"):
                        new_tab()
                    elif arg in ("close", "c", "x"):
                        close_tab()
                    elif arg in ("next", "nxt"):
                        next_tab()
                    elif arg in ("prev", "p"):
                        prev_tab()
                    elif arg.isdigit():
                        switch_tab(int(arg) - 1)
                    elif arg.split()[:1] == ["rename"]:
                        nm = rest.strip()[len("rename"):].strip()
                        if tab_idx >= len(tabs):
                            pass
                        else:
                            if tabs[tab_idx] is None:
                                tab_snapshot()
                            tabs[tab_idx]["name"] = nm
                            set_status(f"标签页 {tab_idx + 1} 重命名为: {nm}" if nm
                                       else "已恢复默认名称")
                            dirty = True
                    elif arg.split()[:1] == ["color"]:
                        want = arg.split()[1:] and arg.split()[1] or ""
                        names = {n: k for k, n in enumerate(TAB_COLOR_NAMES)}
                        if want in names:
                            if tabs[tab_idx] is None:
                                tab_snapshot()
                            tabs[tab_idx]["color"] = names[want]
                            set_status(f"标签页 {tab_idx + 1} 颜色: {want}")
                        else:
                            tab_cycle_color(1)
                        dirty = True
                    else:
                        cmd_error = ("用法: :tab new|close|next|prev|list|1-9|"
                                     "rename 名字|color 默认/绿/黄/蓝/紫/红/青")
                elif cmd_l in ("gotty", "fb", "filebrowser"):
                    open_tool_dialog("gotty" if cmd_l == "gotty" else "filebrowser")
                elif cmd_l in ("term", "here", "newterm", "terminal"):
                    open_terminal_here()
                elif cmd_l in ("services", "svc", "tools"):
                    open_services()
                elif cmd_l in ("range", "cyl", "scope", "sectorrange"):
                    dk_set_range(rest)
                    dirty = True
                elif cmd_l in ("badlist", "bad", "badlist-open"):
                    DK["list_sel"] = 0
                    DK["list_off"] = 0
                    mode = MODE_DISKLIST
                    dirty = True
                elif cmd_l in ("menu", "menubar"):
                    arg = (rest or "").strip().lower()
                    order = {"file": 0, "edit": 1, "view": 2, "tools": 3,
                             "window": 4, "windows": 4, "root": 5, "help": 6}
                    open_menu(order.get(arg, 0))
                elif cmd_l in ("props", "prop", "info"):
                    open_props()
                elif cmd_l in ("open", "openwith", "open-with"):
                    open_openwith()
                elif cmd_l in ("opts", "options", "folderopts", "display"):
                    arg = (rest or "").strip().lower()
                    if arg in ("hidden", "hidden-on"):
                        PREFS["show_hidden"] = True
                        save_prefs()
                        refresh_after_options()
                        set_status("已显示隐藏文件")
                    elif arg in ("hidden-off", "nohidden"):
                        PREFS["show_hidden"] = False
                        save_prefs()
                        refresh_after_options()
                        set_status("已隐藏 . 开头的文件")
                    elif arg in ("ext", "ext-on", "hideext"):
                        PREFS["hide_ext"] = True
                        save_prefs()
                        refresh_after_options()
                        set_status("已隐藏已知文件类型的扩展名")
                    elif arg in ("ext-off", "showext"):
                        PREFS["hide_ext"] = False
                        save_prefs()
                        refresh_after_options()
                        set_status("已显示已知文件类型的扩展名")
                    elif arg in ("reset", "default"):
                        foldopts_reset()
                    else:
                        open_foldopts()
                elif cmd_l in ("dirprops", "folderprops", "folder"):
                    open_folder_props()
                elif cmd_l in ("back", "prev"):
                    nav_jump(-1)
                elif cmd_l in ("fwd", "forward", "next"):
                    nav_jump(1)
                elif cmd_l in ("copy", "cp"):
                    clipboard_mark("copy")
                elif cmd_l in ("cut", "mv"):
                    clipboard_mark("cut")
                elif cmd_l in ("paste", "put"):
                    clipboard_paste()
                elif cmd_l == "history":
                    if not hist_list:
                        set_status(f"历史为空（文件 {HISTORY_FILE}）")
                    else:
                        set_status(f"历史 {len(hist_list)} 条 → 文件 {HISTORY_FILE}")
                elif cmd == "history-clear":
                    hist_list = []
                    save_history(hist_list)
                    set_status(f"历史已清空（{HISTORY_FILE}）")
                else:
                    cmd_error = (f"unknown cmd: {cmd}，支持 cd / select / history / hist / "
                                 "find / props / copy / cut / paste / back / fwd / about / preferences")

                # 成功失败都记入历史（方便直接 ↑ 重试）；:hist 本身不记录
                if not skip_record:
                    hist_list = append_history(hist_list, raw_cmd)
                    cmd_hist_idx = len(hist_list)
                cmd_draft = ""
                # 只有当命令处理完仍在命令行态时才退回列表；
                # :about / :preferences / :hist 已经自己切了 mode，不能被覆盖
                if not cmd_error and mode == MODE_CMDLINE and not stay_cmdline:
                    mode = MODE_LIST
                dirty = True
            else:
                # ←→ / HOME / END / DEL / BS / 可打印字符：统一按光标位置编辑
                new_buf, new_cur, handled = edit_buffer(cmd_buffer, cmd_cur, key)
                if handled:
                    if new_buf != cmd_buffer and cmd_hist_idx < len(hist_list):
                        # 从历史项继续编辑 → 视为新命令，不污染原条目
                        cmd_hist_idx = len(hist_list)
                        cmd_draft = new_buf
                    cmd_buffer, cmd_cur = new_buf, new_cur
                    dirty = True

        # ---- 关于 / 设置（:about / :preferences）----
        elif mode == MODE_ABOUT:
            if key in ("ESC", "ENTER", "q", "Q"):
                mode = MODE_LIST
                dirty = True

        elif mode == MODE_PREFS:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                status_msg = ""
                dirty = True
            elif key == "UP":
                prefs_cursor = max(0, prefs_cursor - 1)
                settings_note = ""
                dirty = True
            elif key == "DOWN":
                prefs_cursor = min(7, prefs_cursor + 1)
                settings_note = ""
                dirty = True
            elif key in ("LEFT", "-", "_"):
                if prefs_cursor == 0:
                    PREFS["passes"] = max(1, PREFS["passes"] - 1)
                    save_prefs()
                    settings_note = f"passes = {PREFS['passes']}"
                    dirty = True
                elif prefs_cursor == 2:
                    cycle_start_mode(-1)
                    settings_note = "启动路径策略 = " + START_MODE_LABELS[PREFS["start_mode"]]
                    dirty = True
            elif key in ("RIGHT", "+", "="):
                if prefs_cursor == 0:
                    PREFS["passes"] = min(9, PREFS["passes"] + 1)
                    save_prefs()
                    settings_note = f"passes = {PREFS['passes']}"
                    dirty = True
                elif prefs_cursor == 2:
                    cycle_start_mode(+1)
                    settings_note = "启动路径策略 = " + START_MODE_LABELS[PREFS["start_mode"]]
                    dirty = True
            elif key == " ":
                if prefs_cursor == 1:
                    PREFS["use_system_shred"] = not PREFS["use_system_shred"]
                    USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                    save_prefs()
                    settings_note = ("engine = system shred"
                                     if PREFS["use_system_shred"]
                                     else "engine = built-in python")
                    dirty = True
            elif key == "ENTER":
                if prefs_cursor == 0:
                    PREFS["passes"] = PREFS["passes"] % 9 + 1
                    save_prefs()
                    settings_note = f"passes = {PREFS['passes']}"
                    dirty = True
                elif prefs_cursor == 1:
                    PREFS["use_system_shred"] = not PREFS["use_system_shred"]
                    USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                    save_prefs()
                    settings_note = ("engine = system shred"
                                     if PREFS["use_system_shred"]
                                     else "engine = built-in python")
                    dirty = True
                elif prefs_cursor == 2:
                    cycle_start_mode(+1)
                    settings_note = "启动路径策略 = " + START_MODE_LABELS[PREFS["start_mode"]]
                    dirty = True
                elif prefs_cursor == 3:
                    mode = MODE_PREFS_EDIT
                    prefs_edit_buffer = PREFS["default_dir"]
                    prefs_edit_cur = len(prefs_edit_buffer)
                    settings_note = ""
                    dirty = True
                elif prefs_cursor == 4:
                    # 把当前目录记为“上次运行目录”
                    PREFS["last_dir"] = current_pwd
                    save_prefs()
                    settings_note = f"上次目录 = {current_pwd}"
                    dirty = True
                elif prefs_cursor == 5:
                    n = len(hist_list)
                    hist_list = []
                    save_history(hist_list)
                    settings_note = f"已清空 {n} 条 shell history"
                    dirty = True
                elif prefs_cursor == 6:
                    PREFS.update(dict(DEFAULT_PREFS))
                    USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                    save_prefs()
                    settings_note = "已恢复默认设置"
                    dirty = True
                else:
                    mode = MODE_LIST
                    dirty = True
            elif key == "R":
                # 按 R：丢弃内存值，重新从 JSON 读回
                reload_prefs_from_disk()
                settings_note = (f"已从磁盘重载：passes={PREFS['passes']}, "
                                 f"start_mode={PREFS['start_mode']}")
                dirty = True
            elif key == "r":
                PREFS.update(dict(DEFAULT_PREFS))
                USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                save_prefs()
                settings_note = "已恢复默认设置"
                dirty = True

        elif mode == MODE_CONFIG:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                status_msg = ""
                cfg_note = ""
                dirty = True
            elif key == "UP":
                cfg_cursor = max(0, cfg_cursor - 1)
                cfg_note = ""
                dirty = True
            elif key == "DOWN":
                cfg_cursor = min(len(CONFIG_KEYS) - 1, cfg_cursor + 1)
                cfg_note = ""
                dirty = True
            elif key == "ENTER":
                key_name, kind, _ = CONFIG_KEYS[cfg_cursor]
                mode = MODE_CONFIG_EDIT
                cfg_edit_buffer = config_value_to_text(key_name, kind)
                cfg_edit_cur = len(cfg_edit_buffer)
                cfg_note = ""
                dirty = True
            elif key in ("R",):
                reload_prefs_from_disk()
                cfg_note = f"已从磁盘重载：passes={PREFS['passes']}, start_mode={PREFS['start_mode']}"
                dirty = True
            elif key in ("s", "S", "\x13"):
                ok = save_prefs()
                cfg_note = f"已写入 {PREFS_FILE}" if ok else "写入失败（目录不可写）"
                dirty = True
            elif key in ("r",):
                PREFS.update(dict(DEFAULT_PREFS))
                USE_SYSTEM_SHRED = PREFS["use_system_shred"]
                ok = save_prefs()
                cfg_note = "已恢复默认并保存" if ok else "已恢复默认（保存失败，仅内存生效）"
                dirty = True

        elif mode == MODE_APPBROWSE:
            if key in ("ESC", "q"):
                mode = MODE_OPENWITH
                dirty = True
            elif key == "UP":
                ab_sel = max(0, ab_sel - 1)
                ab_prefix = ""
                dirty = True
            elif key == "DOWN":
                ab_sel = min(max(0, len(ab_entries) - 1), ab_sel + 1)
                ab_prefix = ""
                dirty = True
            elif key in ("PGUP", "HOME"):
                h, _ = stdscr.getmaxyx()
                page = max(1, (h - 1) - 6)
                ab_sel = 0 if key == "HOME" else max(0, ab_sel - page)
                ab_prefix = ""
                dirty = True
            elif key in ("PGDN", "END"):
                h, _ = stdscr.getmaxyx()
                page = max(1, (h - 1) - 6)
                ab_sel = (max(0, len(ab_entries) - 1) if key == "END"
                          else min(max(0, len(ab_entries) - 1), ab_sel + page))
                ab_prefix = ""
                dirty = True
            elif key in ("BACKSPACE", "ALT_LEFT", "LEFT"):
                app_browse_up()
            elif key == "ENTER":
                app_browse_enter()
            elif key == "RIGHT":
                app_browse_enter()
            elif isinstance(key, str) and len(key) == 1 and ord(key) >= 33:
                app_browse_jump(key)

        elif mode == MODE_OPENSEARCH:
            progs = filtered_programs()
            if key in ("ESC", "q"):
                mode = MODE_OPENWITH
                dirty = True
            elif key == "UP":
                ow_prog_sel = max(0, ow_prog_sel - 1)
                dirty = True
            elif key == "DOWN":
                ow_prog_sel = min(max(0, len(progs) - 1), ow_prog_sel + 1)
                dirty = True
            elif key in ("PGUP", "HOME"):
                h, _ = stdscr.getmaxyx()
                page = max(1, (h - 1) - 7)
                ow_prog_sel = 0 if key == "HOME" else max(0, ow_prog_sel - page)
                dirty = True
            elif key in ("PGDN", "END"):
                h, _ = stdscr.getmaxyx()
                page = max(1, (h - 1) - 7)
                ow_prog_sel = (max(0, len(progs) - 1) if key == "END"
                               else min(max(0, len(progs) - 1), ow_prog_sel + page))
                dirty = True
            elif key == "ENTER":
                run_searched_program()
            elif key == "\x0f":       # Ctrl+O：找不到程序就手动挑二进制
                open_app_browse()
            elif key == "ALT_O":
                open_app_browse()
            elif key == "\x06":       # Ctrl+F：重新扫描程序清单
                system_programs(refresh=True)
                set_status(f"已重新扫描：{len(system_programs())} 个程序")
                dirty = True
            else:
                new_buf, new_cur, handled = edit_buffer(ow_filter, ow_cur, key)
                if handled:
                    ow_filter, ow_cur = new_buf, new_cur
                    ow_prog_sel = 0
                    dirty = True

        elif mode == MODE_OPENWITH:
            if key in ("\x0f", "ALT_O"):
                open_app_browse()
            elif key in ("ESC", "q"):
                mode = MODE_LIST
                set_status("已取消打开方式")
                dirty = True
            elif key == "UP":
                ow_sel = max(0, ow_sel - 1)
                dirty = True
            elif key == "DOWN":
                ow_sel = min(max(0, len(ow_items) - 1), ow_sel + 1)
                dirty = True
            elif key in ("PGUP", "HOME"):
                h, _ = stdscr.getmaxyx()
                if key == "HOME":
                    ow_sel = 0
                else:
                    ow_sel = max(0, ow_sel - max(1, (h - 1) - 7))
                dirty = True
            elif key in ("PGDN", "END"):
                h, _ = stdscr.getmaxyx()
                if key == "END":
                    ow_sel = max(0, len(ow_items) - 1)
                else:
                    ow_sel = min(max(0, len(ow_items) - 1),
                                 ow_sel + max(1, (h - 1) - 7))
                dirty = True
            elif key == "r":
                open_openwith()
            elif key in ("a", "A"):
                assoc_apply_current()
            elif key == "ENTER":
                run_open_with()
            elif key.isdigit():
                run_open_with(int(key) - 1)

        elif mode == MODE_ROOT:
            dk = DK
            lvl0 = list(DK_TREE.keys())
            subs = list(DK_TREE.get(lvl0[dk["root_sel"]], {}).keys())
            cur1 = subs[max(0, min(dk["root_sub"], len(subs) - 1))] if subs else ""
            items = DK_TREE.get(lvl0[dk["root_sel"]], {}).get(cur1, []) or []
            if key in ("ESC", "q", "LEFT"):
                if dk["root_level"] > 0:
                    dk["root_level"] -= 1
                else:
                    mode = MODE_LIST
                dirty = True
            elif key in ("RIGHT", "ENTER"):
                if dk["root_level"] == 0:
                    if subs:
                        dk["root_level"] = 1
                elif dk["root_level"] == 1:
                    if items:
                        dk["root_item"] = 0
                        dk["root_level"] = 2
                    else:
                        root_launch(cur1, "")
                else:
                    root_launch(cur1, items[max(0, min(dk["root_item"],
                                                       len(items) - 1))]
                               if items else "")
                dirty = True
            elif key in ("UP", "DOWN"):
                step = -1 if key == "UP" else 1
                if dk["root_level"] == 0:
                    dk["root_sel"] = max(0, min(len(lvl0) - 1, dk["root_sel"] + step))
                    dk["root_sub"] = 0
                    dk["root_item"] = 0
                elif dk["root_level"] == 1:
                    dk["root_sub"] = max(0, min(max(0, len(subs) - 1),
                                                dk["root_sub"] + step))
                    dk["root_item"] = 0
                else:
                    dk["root_item"] = max(0, min(max(0, len(items) - 1),
                                                 dk["root_item"] + step))
                dirty = True

        elif mode == MODE_XCOPY:
            xc = XC
            if key == "ESC":
                if xc["state"] == "running":
                    xc["stop"] = True
                    xc["msg"] = "正在停止…"
                else:
                    mode = MODE_ROOT
                dirty = True
            elif key in ("\t", "TAB", "BTAB") and xc["state"] != "running":
                xc["field"] = 1 - xc["field"]
                dirty = True
            elif key in ("d", "D") and xc["state"] != "running":
                xc_cycle(xc["field"], "disk")
                dirty = True
            elif key in ("p", "P") and xc["state"] != "running":
                xc_cycle(xc["field"], "part")
                dirty = True
            elif key in ("s", "S") and xc["state"] != "running":
                f = "src" if xc["field"] == 0 else "dst"
                order = ["disk", "part", "image"]
                cur = order.index(xc[f + "_kind"])
                xc[f + "_kind"] = order[(cur + 1) % 3]
                if xc[f + "_kind"] == "image" and not xc[f + "_img"]:
                    xc[f + "_img"] = xc_default_img(f + ".img")
                xc["confirm"], xc["state"], xc["done"] = False, "idle", 0
                xc["msg"] = f"{f} 类型改为 {xc[f + '_kind']}"
                dirty = True
            elif key in ("BACKSPACE", "DEL") and xc["state"] != "running":
                f = "src" if xc["field"] == 0 else "dst"
                if xc[f + "_kind"] == "image" and xc[f + "_img"]:
                    xc[f + "_img"] = xc[f + "_img"][:-1]
                    xc["confirm"] = False
                dirty = True
            elif isinstance(key, str) and len(key) == 1 and key >= " " and xc["state"] != "running":
                f = "src" if xc["field"] == 0 else "dst"
                if xc[f + "_kind"] == "image":
                    if len(xc[f + "_img"]) < 400:
                        xc[f + "_img"] += key
                    xc["confirm"] = False
                else:
                    xc["msg"] = "这一侧是磁盘/分区，路径不能手改；S 换成镜像或 D 换盘"
                dirty = True
            elif key == "ENTER":
                if xc["state"] == "running":
                    xc["msg"] = "正在复制（ESC 先停）"
                elif not xc["confirm"]:
                    try:
                        xc_plan()
                    except ValueError as e:
                        xc["state"] = "error"
                        xc["msg"] = str(e)
                    else:
                        xc["confirm"] = True
                        xc["msg"] = "再按一次 ENTER 确认开始"
                    dirty = True
                else:
                    xc["confirm"] = False
                    xc_start()
                    dirty = True

        elif mode == MODE_SECWIPE:
            sw = SW
            if sw["state"] == "running" and key not in ("ESC",):
                # 写盘时只认 ESC
                dirty = True
            elif key in ("\t", "TAB", "BTAB", "UP", "DOWN") and sw["state"] != "running":
                sw["edit"] = 1 - sw["edit"]
                sw["editing"] = False      # 换字段后第一下数字是「重填」
            elif key in tuple("0123456789") and sw["state"] != "running":
                fk = "start_s" if sw["edit"] == 0 else "end_s"
                cur = str(sw[fk])
                newv = (cur + key) if sw["editing"] else key
                if len(newv) <= 12:
                    sw[fk] = newv
                sw["editing"] = True
                sw["state"] = "idle"
                sw["msg"] = "编辑中…ENTER 确认范围（进度仍按上次确认的范围）"
                dirty = True
            elif key in ("BACKSPACE", "DEL") and sw["state"] != "running":
                fk = "start_s" if sw["edit"] == 0 else "end_s"
                cur = str(sw[fk])
                sw[fk] = cur[:-1] if len(cur) > 1 else "0"
                sw["editing"] = True
                sw["msg"] = "编辑中…ENTER 确认范围"
                dirty = True
            elif key == "ESC":
                if sw["state"] == "running":
                    sw["stop"] = True
                    sw["msg"] = "正在停止…"
                else:
                    mode = MODE_ROOT
                dirty = True
            elif key in ("r", "R"):
                if sw["state"] == "running":
                    sw["msg"] = "写盘过程中不能换填充方式"
                else:
                    sw["fill"] = "random" if sw["fill"] == "zero" else "zero"
                    sw["confirm"] = False
                    sw["done"] = 0
                    sw["state"] = "idle"
                    sw["msg"] = ("填充方式改为 " +
                                 ("全 0" if sw["fill"] == "zero" else "随机数据"))
                dirty = True
            elif key == "ENTER":
                if sw["state"] == "running":
                    sw["msg"] = "正在写（ESC 先停）"
                elif sw["editing"]:
                    sw["editing"] = False
                    sw_apply_custom("范围已确认，再按 ENTER 开始")
                    dirty = True
                elif not sw["ranges"] or sw["total"] <= 0:
                    sw["msg"] = "没有可写的扇区范围"
                elif not sw["confirm"]:
                    sw["confirm"] = True
                    sw["msg"] = "再按一次 ENTER 确认开写"
                else:
                    sw["confirm"] = False
                    sw_start()
                dirty = True

        elif mode == MODE_XFER:
            xf = XFER
            if key in ("p", "P") and xf["phase"] not in ("done", "cancelled", "error"):
                xf["paused"] = not xf["paused"]
                xf["msg"] = "已暂停" if xf["paused"] else "继续"
            elif key in ("x", "X", "ESC", "q"):
                if xf["active"]:
                    xf["cancel"] = True
                    xf["paused"] = False
                    xf["msg"] = "正在取消…（当前文件写完就停）"
                else:
                    mode = MODE_LIST
            elif key in ("m", "M"):
                xf["minimized"] = True
                mode = MODE_LIST
                set_status(f"📦 {('移动' if xf['kind'] == 'move' else '复制')}转到后台，"
                            f"继续操作文件系统；F8 查看进度")
            elif key == "ENTER":
                if xf["active"]:
                    xf["msg"] = "还在跑：可以 m 最小化，或 x 取消"
                else:
                    mode = MODE_LIST
                    rescan_directory()
            dirty = True

        elif mode == MODE_CLAMSCAN:
            cv = CV
            if key in ("ESC", "q"):
                if cv["state"] in ("running", "prepare"):
                    cv["stop"] = True
                    cv["msg"] = ("正在停止…（当前批扫完就停）"
                                 if cv["state"] == "running"
                                 else "正在停止…（目录展开阶段，马上退出）")
                else:
                    mode = MODE_LIST
                dirty = True
            elif key == "ENTER":
                if cv["state"] in ("running", "prepare"):
                    cv["msg"] = "扫描中：先 ESC 停止，再 ENTER 返回"
                else:
                    mode = MODE_LIST
                dirty = True
            elif key in ("UP", "DOWN") and cv["found"]:
                step = -1 if key == "UP" else 1
                cv["off"] = max(0, min(max(0, len(cv["found"]) - 1), cv["off"] + step))
                dirty = True

        elif mode == MODE_DISK:
            dk = DK
            nc = len(dk["cells"]) or 1
            cur = max(0, min(nc - 1, dk["sel_cell"]))
            h2, w2 = stdscr.getmaxyx()
            map_cols = dk_map_cols(w2)
            if dk["confirm"]:
                if key == "ENTER":
                    dk["confirm"] = False
                    dk_repair_cell()
                elif key in ("ESC", "q"):
                    dk["confirm"] = False
                    dk["msg"] = "已取消修复"
                dirty = True
            elif key in ("ESC", "q"):
                if dk["state"] == "running":
                    dk["stop"] = True
                    dk["msg"] = "正在停止…（当前块读完就停）"
                else:
                    mode = MODE_ROOT
                dirty = True
            elif key in ("d", "D"):
                if dk["state"] == "running":
                    dk["msg"] = "扫描中不能换盘：先 ESC 停止"
                elif dk["disks"]:
                    dk["disk_idx"] = (dk["disk_idx"] + 1) % len(dk["disks"])
                    dk_scan_parts()
                    for k2 in ("cells", "bad_offsets", "off", "total"):
                        dk[k2] = [] if k2 in ("cells", "bad_offsets") else 0
                    dk["ncells"] = 0
                    dk["bad"] = 0
                    dk["state"] = "idle"
                    dk["msg"] = f"已选磁盘 {dk['disks'][dk['disk_idx']][0]}"
                else:
                    dk["msg"] = "没有可选的块设备"
                dirty = True
            elif key in ("p", "P"):
                if dk["state"] == "running":
                    dk["msg"] = "扫描中不能换分区：先 ESC 停止"
                elif dk["parts"]:
                    dk["part_idx"] = (dk["part_idx"] + 1) % len(dk["parts"])
                    dk["cells"] = []
                    dk["ncells"] = 0
                    dk["bad_offsets"] = []
                    dk["off"] = 0
                    dk["total"] = 0
                    dk["bad"] = 0
                    dk["state"] = "idle"
                    dk["msg"] = f"已选分区 {dk['parts'][dk['part_idx']][0]}"
                else:
                    dk["msg"] = "这个磁盘没有分区"
                dirty = True
            elif key == "ENTER":
                dk_start_scan()
                dirty = True
            elif key in ("CTRL_ENTER", "R", "\x12"):
                if dk["state"] == "running":
                    dk["msg"] = "扫描中不修复：先 ESC 停止，再按 R 修"
                elif not [1 for (c, _o) in dk["bad_offsets"] if c == cur]:
                    dk["msg"] = "这个柱面没有坏块记录（先 ENTER 扫一遍）"
                else:
                    dk["confirm"] = True
                    dk["msg"] = ""
                dirty = True
            elif key in ("LEFT", "RIGHT", "UP", "DOWN"):
                step = 1 if key == "RIGHT" else -1 if key == "LEFT" \
                    else map_cols if key == "DOWN" else -map_cols
                dk["sel_cell"] = max(0, min(nc - 1, cur + step))
                dirty = True
            elif key in ("l", "L"):       # 坏道清单
                if not dk["bad_offsets"]:
                    dk["msg"] = "还没有坏道记录（先 ENTER 扫一遍）"
                else:
                    dk["list_sel"] = 0
                    dk["list_off"] = 0
                    mode = MODE_DISKLIST
                dirty = True
            elif key in ("b", "B"):       # 跳到下一个坏块格
                bad_cells = [i for i, v in enumerate(dk["cells"]) if v == 7]
                if not bad_cells:
                    dk["msg"] = "没有“损坏”格（先扫描；或坏块都已修复）"
                else:
                    nxt = [c for c in bad_cells if c > cur]
                    dk["sel_cell"] = nxt[0] if nxt else bad_cells[0]
                    dk["msg"] = (f"坏块格 #{dk['sel_cell']:06d}"
                                 f"（共 {len(bad_cells)} 个）")
                dirty = True

        elif mode == MODE_PARTMNGR:
            dk = DK
            npart = len(dk["pt_parts"])
            if key in ("ESC", "q"):
                mode = MODE_ROOT
                dirty = True
            elif key in ("UP", "DOWN"):
                PM["sel"] = max(0, min(max(0, npart - 1),
                                      PM["sel"] + (1 if key == "DOWN" else -1)))
                dk["pt_msg"] = ""
                dirty = True
            elif key in ("d", "D"):
                if dk["disks"]:
                    dk["disk_idx"] = (dk["disk_idx"] + 1) % len(dk["disks"])
                    dk_scan_parts()
                    pt_refresh()
                    PM["sel"] = 0
                    dk["pt_msg"] = f"已切到磁盘 {dk['disks'][dk['disk_idx']][0]}"
                else:
                    dk["pt_msg"] = "没有可选的磁盘"
                dirty = True
            elif key == "ENTER" and PM["pre"]:
                pre = PM["pre"]
                PM["pre"] = ""
                part_dispatch(pre)
            elif key in ("n", "N"):
                part_dispatch("create")
            elif key in ("a", "A"):
                part_dispatch("delete")
            elif key in ("r", "R"):
                part_dispatch("rename")
            elif key in ("s", "S"):
                part_dispatch("resize")
            elif key in ("m", "M"):
                part_dispatch("mbr")
            elif key in ("f", "F"):
                part_dispatch("refresh")
            elif key in ("t", "T"):
                part_dispatch("label")

        elif mode == MODE_PARTFORM:
            if key in ("ESC", "q"):
                mode = MODE_PARTMNGR
                dirty = True
            elif key == "ENTER":
                vals = {f0["k"]: f0["val"].strip() for f0 in PF["fields"]}
                try:
                    desc, cmds, warn, soft = PF["cb"](vals)
                except ValueError as e:
                    PF["note"] = str(e)
                    dirty = True
                else:
                    PF["note"] = ""
                    px_begin(desc, cmds, warn, soft == "soft")
                    PX["back"] = MODE_PARTMNGR
            elif key in ("\t", "TAB", "DOWN"):
                PF["sel"] = (PF["sel"] + 1) % max(1, len(PF["fields"]))
                dirty = True
            elif key in ("BTAB", "UP"):
                PF["sel"] = (PF["sel"] - 1) % max(1, len(PF["fields"]))
                dirty = True
            else:
                f0 = PF["fields"][min(PF["sel"], len(PF["fields"]) - 1)]
                nv, nc, handled = edit_buffer(f0["val"], f0["cur"], key)
                if handled:
                    f0["val"], f0["cur"] = nv, nc
                    PF["note"] = ""
                    dirty = True

        elif mode == MODE_PARTEXEC:
            if PX["state"] == "confirm":
                if key == "ENTER":
                    px_run()
                elif key in ("ESC", "q"):
                    mode = PX["back"] or MODE_PARTMNGR
                    dirty = True
            elif key in ("r", "R"):
                px_run()
            elif key in ("ENTER", "ESC", "q"):
                mode = PX["back"] or MODE_PARTMNGR
                dirty = True

        elif mode == MODE_DISKLIST:
            dk = DK
            ents = dk["bad_offsets"]
            n = len(ents)
            if key in ("ESC", "q"):
                mode = MODE_DISK
                dirty = True
            elif key == "ENTER" and n:
                cell = ents[min(n - 1, dk["list_sel"])][0]
                dk["sel_cell"] = cell
                dk["msg"] = (f"已跳到柱面 #{cell:06d}"
                             f"（第 {min(n, dk['list_sel']) + 1} 条坏道记录）")
                mode = MODE_DISK
                dirty = True
            elif key in ("UP", "DOWN", "PGUP", "PGDN", "HOME", "END") and n:
                h4, w4 = stdscr.getmaxyx()
                page = max(1, (btn_row - 2) - 4)
                step = {"UP": -1, "DOWN": 1, "PGUP": -page,
                        "PGDN": page, "HOME": -n, "END": n}[key]
                dk["list_sel"] = max(0, min(n - 1, dk["list_sel"] + step))
                dirty = True

        elif mode == MODE_TOOLDLG:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                dirty = True
            elif key == "ENTER":
                vals = {f0["k"]: f0["val"].strip() for f0 in TD["fields"]}
                if TD["kind"] == "html":
                    try:
                        set_status(html_export_tree(vals))
                    except ValueError as e:
                        TD["note"] = str(e)
                        dirty = True
                    else:
                        mode = MODE_LIST
                        dirty = True
                elif TD["kind"] == "vdisk":
                    try:
                        set_status(create_vdisk(vals))
                    except ValueError as e:
                        TD["note"] = str(e)
                        dirty = True
                    else:
                        mode = MODE_LIST
                        dirty = True
                elif TD["kind"] == "advopen":
                    adv_open_run(vals)
                    dirty = True
                else:
                    try:
                        label, argv, url = TD["cb"](vals)
                    except ValueError as e:
                        TD["note"] = str(e)
                        dirty = True
                    else:
                        err = sv_spawn(label, argv, url)
                        if err:
                            TD["note"] = err
                            dirty = True
                        else:
                            mode = MODE_SERVICES
                            SV["msg"] = f"已启动 {label} → {url}"
                            dirty = True
            elif key in ("\t", "TAB"):
                k = TD["fields"][min(TD["sel"], len(TD["fields"]) - 1)]["k"]
                if k in ("prog", "root"):
                    open_tool_pick("prog" if k == "prog" else "dir")
                else:
                    TD["sel"] = (TD["sel"] + 1) % max(1, len(TD["fields"]))
                    dirty = True
            elif key == "DOWN":
                TD["sel"] = (TD["sel"] + 1) % max(1, len(TD["fields"]))
                dirty = True
            elif key in ("BTAB", "UP"):
                TD["sel"] = (TD["sel"] - 1) % max(1, len(TD["fields"]))
                dirty = True
            else:
                f0 = TD["fields"][min(TD["sel"], len(TD["fields"]) - 1)]
                nv, nc, handled = edit_buffer(f0["val"], f0["cur"], key)
                if handled:
                    f0["val"], f0["cur"] = nv, nc
                    TD["note"] = ""
                    dirty = True

        elif mode == MODE_TOOLPICK:
            isdir = TP["kind"] == "dir"
            if key in ("ESC", "q"):
                mode = MODE_TOOLDLG
                dirty = True
            elif isdir:
                items = [("✔", "选用此目录")] + tp_dirs()
                total = max(1, len(items))
                if key == "UP":
                    TP["sel"] = max(0, TP["sel"] - 1)
                elif key == "DOWN":
                    TP["sel"] = min(total - 1, TP["sel"] + 1)
                elif key in ("PGUP", "HOME"):
                    TP["sel"] = 0 if key == "HOME" else max(0, TP["sel"] - 8)
                elif key in ("PGDN", "END"):
                    TP["sel"] = (total - 1 if key == "END"
                                 else min(total - 1, TP["sel"] + 8))
                elif key == "ENTER":
                    if TP["sel"] == 0:
                        tp_apply(True)
                    else:
                        nm, fp = items[TP["sel"]]
                        TP["path"] = fp
                        TP["sel"] = 0
                elif key in ("BACKSPACE", "BS", "LEFT"):
                    up = os.path.dirname(TP["path"].rstrip("/")) or "/"
                    if up != TP["path"]:
                        TP["path"] = up
                        TP["sel"] = 0
                dirty = True
            else:
                progs = tp_progs()
                total = max(1, len(progs) + 1)
                if key == "UP":
                    TP["sel"] = max(0, TP["sel"] - 1)
                    dirty = True
                elif key == "DOWN":
                    TP["sel"] = min(total - 1, TP["sel"] + 1)
                    dirty = True
                elif key in ("PGUP", "HOME"):
                    TP["sel"] = 0 if key == "HOME" else max(0, TP["sel"] - 8)
                    dirty = True
                elif key in ("PGDN", "END"):
                    TP["sel"] = (total - 1 if key == "END"
                                 else min(total - 1, TP["sel"] + 8))
                    dirty = True
                elif key == "ENTER":
                    if TP["sel"] == 0:
                        mode = MODE_TOOLDLG
                        dirty = True
                    else:
                        tp_apply(False)
                    dirty = True
                elif key == "\x06":       # Ctrl+F 重扫
                    system_programs(refresh=True)
                    TP["msg"] = f"已重扫：{len(system_programs())} 个"
                    dirty = True
                else:
                    nv, nc, handled = edit_buffer(TP["filter"], TP["cur"], key)
                    if handled:
                        TP["filter"], TP["cur"] = nv, nc
                        TP["sel"] = 0
                        TP["msg"] = ""
                        dirty = True

        elif mode == MODE_SERVICES:
            if key in ("ESC", "q", "ENTER"):
                mode = MODE_LIST
                dirty = True
            elif key in ("UP", "DOWN"):
                SV["sel"] = max(0, min(max(0, len(SV["items"]) - 1),
                                      SV["sel"] + (1 if key == "DOWN" else -1)))
                dirty = True
            elif key in ("x", "X"):
                SV["msg"] = sv_kill(SV["sel"])
                dirty = True
            elif key in ("r", "R"):
                SV["items"] = [it for it in SV["items"]
                               if it["proc"].poll() is None]
                SV["sel"] = max(0, min(SV["sel"], max(0, len(SV["items"]) - 1)))
                SV["msg"] = f"运行中 {len(SV['items'])} 个"
                dirty = True

        elif mode == MODE_VFSLOAD:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                dirty = True
            elif key == "ENTER":
                vf_load(VF["pathbuf"])
            elif key == "TAB":
                newarg, _cands, hint = complete_path(VF["pathbuf"], current_pwd)
                if newarg:
                    VF["pathbuf"] = newarg
                    VF["pathcur"] = len(newarg)
                    VF["note"] = ""
                else:
                    VF["note"] = hint
                dirty = True
            else:
                nb, nc, ok = edit_buffer(VF["pathbuf"], VF["pathcur"], key)
                if ok:
                    VF["pathbuf"] = nb
                    VF["pathcur"] = nc
                    VF["note"] = ""
                    dirty = True

        elif mode == MODE_VFSPICK:
            n = len(VF["parts"])
            if key in ("ESC", "q"):
                vf_close(quiet=True)
                mode = MODE_LIST
                dirty = True
            elif key in ("UP", "DOWN"):
                VF["part_sel"] = max(0, min(max(0, n - 1),
                                           VF["part_sel"] + (1 if key == "DOWN" else -1)))
                dirty = True
            elif key == "ENTER" and n:
                vf_mount(VF["parts"][min(VF["part_sel"], n - 1)])
            elif key in ("f", "F5"):
                dirty = True

        elif mode == MODE_VFS:
            n = len(VF["entries"])
            page = max(1, VF.get("page", 10))
            ent = VF["entries"][min(VF["sel"], n - 1)] if n else None
            if key in ("ESC", "BS", "ALT_BS"):
                vf_up()
            elif key == "UP":
                VF["sel"] = max(0, VF["sel"] - 1)
                VF["msg"] = ""
                dirty = True
            elif key == "DOWN":
                VF["sel"] = max(0, min(max(0, n - 1), VF["sel"] + 1))
                VF["msg"] = ""
                dirty = True
            elif key in ("PGUP", "PGDN"):
                step = page if key == "PGDN" else -page
                VF["sel"] = max(0, min(max(0, n - 1), VF["sel"] + step))
                dirty = True
            elif key == "HOME":
                VF["sel"] = 0
                dirty = True
            elif key == "END":
                VF["sel"] = max(0, n - 1)
                dirty = True
            elif key == "ENTER" and ent:
                vf_enter()
            elif key in ("F", "ALT_F"):
                vf_menu_open()
            elif key in (" ", "SPACE"):
                if ent:
                    if VF["sel"] in VF["selected"]:
                        VF["selected"].discard(VF["sel"])
                    else:
                        VF["selected"].add(VF["sel"])
                    VF["msg"] = f"已勾选 {len(VF['selected'])} 项"
                    dirty = True
            elif key in ("a", "A", "\x01"):
                vf_select_all()
            elif key in ("e", "E") and ent:
                vf_edit(ent)
            elif key in ("n", "N"):
                vf_name_start("file", "新建文件：写文件名（可带扩展名）")
            elif key in ("m", "M"):
                vf_name_start("dir", "新建文件夹：写文件夹名")
            elif key in ("t", "T"):
                vf_new_text()
            elif key in ("k", "K"):
                vf_new_brief()
            elif key in ("v", "V"):
                vf_new_vcf()
            elif key in ("r", "R") and ent:
                VF["nameraw"] = ent["name"]
                vf_name_start("rename", f"改名：{ent['name']} →", "")
            elif key in ("d", "D") and ent:
                vf_delete(ent)
            elif key in ("x", "X") and ent:
                vf_export(ent)
            elif key in ("p", "P"):
                vf_name_start("import", "从本机导入：写本机上的文件路径")
            elif key in ("i", "I"):
                vf_show_info()
            elif key in ("u", "U", "q"):
                vf_close()
                mode = MODE_LIST
                dirty = True
            elif key in ("f", "F5"):
                vf_refresh(keep_sel=True)

        elif mode == MODE_VFSAUDIO:
            vfa_handle_key(key)

        elif mode == MODE_VFSMENU:
            items = VF_FILE_MENU
            if key in ("ESC", "q"):
                mode = MODE_VFS
                dirty = True
            elif key == "UP":
                VF["menu_sel"] = max(0, VF["menu_sel"] - 1)
                dirty = True
            elif key == "DOWN":
                VF["menu_sel"] = min(len(items) - 1, VF["menu_sel"] + 1)
                dirty = True
            elif key in ("HOME",):
                VF["menu_sel"] = 0
                dirty = True
            elif key in ("END",):
                VF["menu_sel"] = len(items) - 1
                dirty = True
            elif key == "ENTER":
                _label, act = items[VF["menu_sel"]]
                vf_menu_action(act)
                dirty = True

        elif mode == MODE_VFSPROPS:
            p = VF.get("prop") or {}
            if key in ("ESC", "q"):
                mode = MODE_VFS
                dirty = True
            elif key == "ENTER":
                vf_props_apply()
            elif key in ("r", "R"):
                vf_props_toggle(0x01)
                dirty = True
            elif key in ("h", "H"):
                vf_props_toggle(0x02)
                dirty = True
            elif key in ("s", "S"):
                vf_props_toggle(0x04)
                dirty = True
            elif key in ("a", "A"):
                vf_props_toggle(0x20)
                dirty = True
            elif key == " ":
                pass

        elif mode == MODE_VFSOPEN:
            if key in ("ESC", "q"):
                mode = MODE_VFS
                VF["msg"] = ""
                dirty = True
            elif key == "ENTER":
                vf_openwith_apply()
            else:
                nb, nc, ok = edit_buffer(VF.get("openbuf", ""),
                                         VF.get("opencur", 0), key)
                if ok:
                    VF["openbuf"], VF["opencur"] = nb, nc
                    VF["msg"] = ""
                    dirty = True

        elif mode == MODE_VFSNAME:
            if key == "ESC":
                mode = MODE_VFS
                VF["msg"] = ""
                dirty = True
            elif key == "ENTER":
                vf_name_apply()
            else:
                nb, nc, ok = edit_buffer(VF["namebuf"], VF["namecur"], key)
                if ok:
                    VF["namebuf"] = nb
                    VF["namecur"] = nc
                    VF["msg"] = ""
                    dirty = True

        elif mode == MODE_VFSVIEW:
            total = len(VF["view"])
            page = max(1, VF.get("page", 10))
            if key in ("ESC", "ENTER", "q"):
                mode = MODE_VFS
                dirty = True
            elif key == "UP":
                VF["view_off"] = max(0, VF["view_off"] - 1)
                dirty = True
            elif key == "DOWN":
                VF["view_off"] = min(max(0, total - 1), VF["view_off"] + 1)
                dirty = True
            elif key in ("PGUP", "PGDN"):
                step = page if key == "PGDN" else -page
                VF["view_off"] = max(0, min(max(0, total - 1),
                                            VF["view_off"] + step))
                dirty = True
            elif key == "HOME":
                VF["view_off"] = 0
                dirty = True
            elif key == "END":
                VF["view_off"] = max(0, total - 1)
                dirty = True

        elif mode == MODE_RENAME:
            if key == "ESC":
                mode = MODE_LIST
                set_status("已取消重命名")
                dirty = True
            elif key == "ENTER":
                apply_quick_rename()
            else:
                new_buf, new_cur, handled = edit_buffer(rename_buf, rename_cur, key)
                if handled:
                    rename_buf, rename_cur = new_buf, new_cur
                    rename_note = ""
                    dirty = True

        elif mode == MODE_MKDIR:
            if key == "ESC":
                mode = MODE_LIST
                set_status("已取消新建")
                dirty = True
            elif key == "ENTER":
                apply_new_folder()
            else:
                new_buf, new_cur, handled = edit_buffer(mkdir_buf, mkdir_cur, key)
                if handled:
                    mkdir_buf, mkdir_cur = new_buf, new_cur
                    mkdir_note = ""
                    dirty = True

        elif mode == MODE_TABNAME:
            if key == "ESC":
                mode = MODE_LIST
                set_status("已取消重命名")
                dirty = True
            elif key == "ENTER":
                apply_tab_rename()
            elif key == "ALT_C":
                tab_cycle_color(1)
            else:
                new_buf, new_cur, handled = edit_buffer(tab_name_buf, tab_name_cur, key)
                if handled:
                    tab_name_buf, tab_name_cur = new_buf, new_cur
                    dirty = True

        elif mode == MODE_FOLDOPTS:
            if key in ("ESC", "q"):
                mode = MODE_LIST
                save_prefs()
                dirty = True
            elif key == "UP":
                foldopts_idx = max(0, foldopts_idx - 1)
                foldopts_note = ""
                dirty = True
            elif key == "DOWN":
                foldopts_idx = min(len(FOLDOPTS), foldopts_idx + 1)
                foldopts_note = ""
                dirty = True
            elif key in ("ENTER", " ", "SPACE"):
                if foldopts_idx == len(FOLDOPTS):
                    foldopts_reset()
                else:
                    key_name, _lab, kind = FOLDOPTS[foldopts_idx]
                    foldopt_toggle(key_name, kind, 1)
            elif key in ("LEFT", "-"):
                if foldopts_idx < len(FOLDOPTS):
                    key_name, _lab, kind = FOLDOPTS[foldopts_idx]
                    if kind == "cycle":
                        foldopt_toggle(key_name, kind, -1)
                    else:
                        PREFS[key_name] = not bool(PREFS.get(key_name))
                        save_prefs()
                        refresh_after_options()
            elif key in ("RIGHT", "+", "="):
                if foldopts_idx < len(FOLDOPTS):
                    key_name, _lab, kind = FOLDOPTS[foldopts_idx]
                    foldopt_toggle(key_name, kind, 1)
            elif key == "r":
                foldopts_reset()
            elif key == "R":
                PREFS.update(load_prefs())
                USE_SYSTEM_SHRED = bool(PREFS.get("use_system_shred", True))
                refresh_after_options()
                foldopts_note = "已从磁盘重载显示选项"
                dirty = True

        elif mode == MODE_CONFIG_EDIT:
            if key == "ESC":
                mode = MODE_CONFIG
                cfg_note = "已取消修改"
                dirty = True
            elif key == "ENTER":
                key_name, kind, _ = CONFIG_KEYS[cfg_cursor]
                ok, res = parse_config_value(key_name, kind, cfg_edit_buffer)
                if not ok:
                    cfg_note = str(res)
                    dirty = True
                else:
                    PREFS[key_name] = res
                    if key_name == "use_system_shred":
                        USE_SYSTEM_SHRED = bool(res)
                    saved = save_prefs()
                    mode = MODE_CONFIG
                    cfg_note = (f"{key_name} = {res}" if saved
                                else f"{key_name} = {res}（保存失败，仅内存生效）")
                    dirty = True
            else:
                new_buf, new_cur, handled = edit_buffer(cfg_edit_buffer, cfg_edit_cur, key)
                if handled:
                    cfg_edit_buffer, cfg_edit_cur = new_buf, new_cur
                    dirty = True

        elif mode == MODE_PREFS_EDIT:
            if key == "ESC":
                mode = MODE_PREFS
                settings_note = "已取消修改"
                dirty = True
            elif key == "ENTER":
                raw = prefs_edit_buffer.strip()
                if not raw:
                    settings_note = "路径不能为空"
                    dirty = True
                else:
                    p = os.path.abspath(os.path.expanduser(raw))
                    if os.path.isdir(p):
                        PREFS["default_dir"] = p
                        save_prefs()
                        mode = MODE_PREFS
                        settings_note = f"默认目录 → {p}"
                        dirty = True
                    elif os.path.exists(p):
                        settings_note = f"目标不是文件夹: {p}"
                        dirty = True
                    else:
                        settings_note = f"路径不存在: {p}"
                        dirty = True
            else:
                new_buf, new_cur, handled = edit_buffer(prefs_edit_buffer, prefs_edit_cur, key)
                if handled:
                    prefs_edit_buffer, prefs_edit_cur = new_buf, new_cur
                    dirty = True

        # ---- 预览 / 双重确认 ----
        elif mode == MODE_FIND:
            if key == "ESC":
                mode = MODE_LIST
                find_query = ""
                find_cur = len(find_query)
                find_note = ""
                dirty = True
            elif key in ("\t", "TAB", "LEFT", "RIGHT", "BTAB"):
                step = -1 if key in ("LEFT", "BTAB") else 1
                find_scope_idx = (find_scope_idx + step) % len(FIND_SCOPES)
                find_note = f"范围 → {FIND_SCOPES[find_scope_idx]}"
                dirty = True
            elif key == "ENTER":
                run_find()
            else:
                new_buf, new_cur, handled = edit_buffer(find_query, find_cur, key)
                if handled:
                    find_query, find_cur = new_buf, new_cur
                    dirty = True

        elif mode == MODE_FIND_RES:
            if key == "\x06":          # 在结果页再按 Ctrl+F：回到输入框改词
                mode = MODE_FIND
                find_cur = len(find_query)
                dirty = True
            elif key in ("ESC", "q"):
                mode = MODE_LIST
                dirty = True
            elif key == "BACKSPACE":
                mode = MODE_FIND
                dirty = True
            elif key == "UP":
                find_sel = max(0, find_sel - 1)
                dirty = True
            elif key == "DOWN":
                if find_hits:
                    find_sel = min(len(find_hits) - 1, find_sel + 1)
                dirty = True
            elif key == "PGUP":
                find_sel = max(0, find_sel - 10)
                dirty = True
            elif key == "PGDN":
                if find_hits:
                    find_sel = min(len(find_hits) - 1, find_sel + 10)
                dirty = True
            elif key == "ENTER":
                if find_hits:
                    goto_find_hit(find_hits[find_sel])
                else:
                    set_status("没有可跳转的结果")

        elif mode == MODE_PROPS:
            if key in ("i", "I"):
                enter_props_edit()
            elif key in ("ESC", "ENTER", "q"):
                mode = MODE_LIST
                prop_off = 0
                dirty = True
            elif key in ("UP", "PGUP"):
                step = 1 if key == "UP" else 10
                prop_off = max(0, prop_off - step)
                dirty = True
            elif key in ("DOWN", "PGDN"):
                step = 1 if key == "DOWN" else 10
                prop_off = min(max(0, len(prop_text) - 1), prop_off + step)
                dirty = True

        elif mode == MODE_PROPS_EDIT:
            if key == "ESC":
                mode = MODE_PROPS
                prop_msg = ""
                refresh_props()
                dirty = True
            elif key == "UP":
                prop_edit_idx = max(0, prop_edit_idx - 1)
                prop_msg = ""
                dirty = True
            elif key == "DOWN":
                prop_edit_idx = min(len(PROP_FIELDS) - 1, prop_edit_idx + 1)
                prop_msg = ""
                dirty = True
            elif key == "ENTER":
                begin_prop_entry()
            elif key == "r":
                refresh_props()
                prop_msg = "已重新读取磁盘属性"
                dirty = True

        elif mode == MODE_PROPS_ENTRY:
            if key == "ESC":
                mode = MODE_PROPS_EDIT
                prop_msg = "已放弃修改"
                dirty = True
            elif key == "ENTER":
                ok, msg = apply_prop_edit()
                prop_msg = ("✓ " if ok else "✗ ") + msg
                refresh_props()
                mode = MODE_PROPS_EDIT
                dirty = True
            else:
                new_buf, new_cur, handled = edit_buffer(prop_edit_buf, prop_cur, key)
                if handled:
                    prop_edit_buf, prop_cur = new_buf, new_cur
                    dirty = True

        elif mode == MODE_HELP:
            if key in ("ESC", "ENTER", "q", "?"):
                mode = MODE_LIST
                dirty = True

        elif mode == MODE_PREVIEW:
            if key == "ENTER":
                delete_mode = "shred"
                mode = MODE_CONFIRM1
                dirty = True
            elif key == "ESC":
                mode = MODE_LIST
                dirty = True

        elif mode == MODE_CONFIRM1:
            if key == "ENTER":
                mode = MODE_CONFIRM2
                dirty = True
            elif key == "ESC":
                mode = MODE_LIST
                dirty = True

        elif mode == MODE_CONFIRM2:
            if key == "ENTER" and delete_mode == "unlink":
                do_permanent_delete()          # 不覆写，直接移除目录项
            elif key == "ENTER":
                total_file_list.clear()
                missing = 0
                for ent in all_selected_entries:
                    if not os.path.exists(ent["path"]):
                        missing += 1
                        continue
                    total_file_list.extend(collect_all_files(ent["path"]))
                total_file_count = len(total_file_list)
                current_global_idx = 0
                current_file_generator = None
                current_file_pct = 0
                if total_file_count == 0:
                    mode = MODE_LIST
                    set_status(f"选中项已不存在或为空（缺失 {missing} 项），无文件可粉碎")
                else:
                    mode = MODE_SHREDDING
                    dirty = True
            elif key == "ESC":
                mode = MODE_LIST
                dirty = True


if __name__ == "__main__":
    USE_SYSTEM_SHRED = True

    args = sys.argv[1:]
    if "-h" in args or "--help" in args:
        try:
            print(f"FileShredder {VERSION}  用法: python fileshredder.py [起始路径]")
            print("  不带参数        → 默认 /storage/emulated/0/Download/shred_test")
            print("  给一个目录      → 直接从该目录启动")
            print("  给一个文件      → 进入其所在目录并预勾选该文件")
            print("  路径不存在      → 自动回退到最近存在的父目录并在状态栏提示")
            print("")
            print("启动路径策略（:about:preferences 里切换）:")
            print("  default 默认路径      argv 命令行指定")
            print("  cwd     当前目录      last 上次运行目录")
            print("  给了路径参数时永远优先于策略")
            print("")
            print("列表页快捷键:")
            print("  ↑↓/滚轮 移动   SPACE/点击 勾选   ENTER 进目录  BACKSPACE 粉碎(两级确认)")
            print("  Ctrl+C 复制   Ctrl+X 剪切   Ctrl+V 粘贴到当前目录")
            print("      超过 1500 个文件或 20 MB 会弹传输窗口：扫描计数、方块进度、速度/当前/总大小/剩余/ETA")
            print("      p 暂停  x 取消  m 最小化（继续用文件系统）  F8 恢复窗口")
            print("  ALT+←/ALT+BS 返回上一目录   ALT+→ 前进   Ctrl+F 递归搜索   ALT+ENTER 属性")
            print("  F2 重命名光标项（留空回车=取消）   Ctrl+N 新建文件夹（Ctrl+Shift+N 同码）")
            print("  Shift+Delete 彻底删除选中：不覆写、只移除目录项（仍过两级确认）")
            print("  Root 菜单（Alt+D）→ 磁盘 → 磁盘检测（坏块/坏扇区）")
            print("      D 选磁盘  P 选分区  ENTER 扫描  CTRL+ENTER/R 修复  B 跳坏块  L 坏道清单  ESC 停止/退出")
            print("      柱面图 7 档（照 DiskGenius 坏道检测图例）：■优秀 ■良好 ■正常 ■一般 ■欠佳 ■严重 ■损坏")
            print("      □未检测 ■已修复，图例后面带数量；每 MiB 读取越慢档位越低，读不出来才记“损坏”")
            print("      检测范围: :range 100-2000（柱面格号）只扫一段，:range all 回到全盘")
            print("      L 打开坏道清单（序号/柱面/偏移/长度/状态），ENTER 跳到对应柱面；下方进度条")
            print("      扫描需要 root（读 /dev/block 会被拒）；修复=向记录到的坏块写零，会丢该块数据")
            print("  Root → 磁盘 → 分区设备管理（↑↓ 到二级，→ 进三级，7 个动作）")
            print("      列表页: D 换磁盘 | ↑↓ 选分区 | N 建 | A 删 | R 改卷标 | S 改大小 |")
            print("              M 写MBR | F 刷新MBR | T 换分区表类型；ESC 回 Root")
            print("      每一步先给命令预演，再 ENTER 才真写；分区被挂载 / 非 root 一律拒绝")
            print("      改表类型(mklabel) 会清掉全部分区项；改大小后还要 resize2fs 才用满")
            print("      列表下方有容量长条：每个分区一段方块（各自颜色）+ 空闲░，按起止扇区折算位置")
            print("      长条下一行是图例：分区号■ 大小 占比 … ░空闲 大小 占比")
            print("  Root → 磁盘 → 清除扇区数据（格式化扇区）：整盘 填0 / 随机，ENTER 两次开写，ESC 停止")
            print("      = DiskGenius「工具 → 清除扇区数据」：只写扇区，不重建卷；带进度/速度/剩余时间")
            print("      第 5 行「起始扇区 / 结束扇区」可直接输数字：TAB 或 ↑↓ 换字段，")
            print("      第一下数字是重填、再按是续写，BACKSPACE 删末位；ENTER 先落范围，再 ENTER 确认，第三次才写")
            print("  Root → 磁盘 → 擦除空闲空间（格式化空闲区）：只擦分区表里没被分区占用的扇区")
            print("      = DiskGenius「分区 → 清除空闲空间」；跳过前 1 MiB（MBR/GPT 主表）与末尾 33 扇区")
            print("      两者都先给一次「再按 ENTER」确认，写盘需 root（su -c 'fileshredder'）")
            print("  Root → 磁盘数据（Symantec GHOST 的 Local 那套）:")
            print("      磁盘复制到…  镜像文件 / 磁盘设备      （Disk→To Image / Disk→To Disk）")
            print("      分区复制到…  镜像文件 / 目标分区 / 目标磁盘的目标分区（Partition→…）")
            print("      从镜像/磁盘设备复制到… 目标磁盘设备 / 目标磁盘设备的目标分区 / 目标镜像文件")
            print("      页面里 TAB 切源/目标，D 换盘、P 换分区、S 换类型（整盘/分区/镜像），")
            print("      镜像是文件：光标在该字段时直接敲路径，BACKSPACE 删字符")
            print("      目标装不下 / 源=目标 会先报错拒绝；写盘前 ENTER 再确认一次")
            print("  Root → 磁盘数据 → 备份磁盘为虚拟磁盘：VMDK（monolithicFlat 描述符 + -flat.vmdk）"
                  " / VHD（固定）")
            print("  Root → 磁盘数据 → 创建虚拟机磁盘：格式(vmdk/vhd/raw) + 大小(MB) + 输出路径"
                  " + 立即腾出对应空间(y/n)")
            print("      y = 现在就把整块空间划给它（fallocate，失败退回写 0）；n = 只建稀疏文件")
            print("      VHD 会写 512B conectix 尾（固定类型 2，校验和按字节累加求反），数据区按 CHS 补齐")
            print("  File → 导出文件树为 HTML：递归当前目录出自包含 HTML（图标/类型/大小/时间）")
            print("  View → 智能刷新（F5）：先比快照，没变化就不动光标；有变化按名字把光标留在原处")
            print("  Alt+O / File→打开：用默认程序直接打开（菜单项后面括号里是默认程序名）")
            print("      默认程序顺序 = 类型关联 → 系统默认(termux-open/xdg-open) → 打开方式第一项")
            print("  Edit→使用 ClamAV 扫描（选中项里有文件夹才出现）：")
            print("      clamdscan 在就跑逐文件进度；只有 clamscan 就整目录一遍（ESC 停止）")
            print("  Alt+R 打开方式：列表超过屏幕时会自动滚动，右上角显示 [首-末/总数]；Ctrl+O 手动挑二进制")
            print("  所有输入框（命令行 / 搜索 / 属性）支持 ←→ 移动光标、HOME/END 首尾、DEL 删右侧")
            print("  命令行等价: :copy / :cut / :paste / :find kw / :props / :back / :fwd / :hist")
            print("  M 打开菜单栏 File/Edit/View/Tools/Window/Root/Help（ALT+F/E/V/W/D/H 直接开某个菜单）")
            print("  Tools 菜单（用 m 或鼠标点标题，没有 Alt 快捷键）:")
            print("    启动 GoTTY（小弹窗设置程序/参数）: gotty -p 端口 -a 地址 程序 参数，浏览器打开即终端")
            print("    启动 File Browser（网页文件浏览器）: filebrowser -r 根目录 -p 端口 -a 地址")
            print("      弹窗里 TAB/↑↓ 换字段，输入即改，ENTER 启动，ESC 取消；启动后自动跳服务列表显示 URL")
            print("    运行中的服务: ↑↓ 选   X 停止该项   R 清理已退出的   ESC 关闭（进程在后台，不占终端）")
            print("      程序/根目录字段按 TAB 直接开「搜索程序 / 浏览文件夹」小窗，选完写回字段")
            print("    高级打开方式（Tools）: 程序可 TAB 浏览，参数里 {} 逐个替换成目标路径")
            print("      不写 {} 就把目标接在参数最后；「等待退出 y/n」决定是否接管终端等它跑完")
            print("      工作目录、程序都按你填的来，程序不存在 / 目录不存在会当场报错")
            print("    在新 Termux / QT / XFCE 终端标签页中打开: Termux 走 am startservice")
            print("      RunCommandService(WORKDIR=当前目录, login 登录 shell)；桌面上按终端能力传参")
            print("      qterminal --workdir / xfce4-terminal --working-directory / konsole --workdir …")
            print("      判定顺序: 有 DISPLAY/WAYLAND_DISPLAY 且找到终端 → 桌面上开（Termux:X11 里也走这条）")
            print("               再叠一层实测: 爬 /proc 父进程链看 comm（qterminal/xfce4-terminal/com.termux …）")
            print("               父进程是桌面终端 → 用同一个终端开；是 com.termux → 走 am，不再靠猜")
            print("    :gotty / :filebrowser / :services / :term 也能直接开")
            print("  Ctrl+T 新建标签页   Ctrl+W 关闭标签页   ALT+1..9 切标签   点底栏也能切")
            print("  ALT+R 打开方式（列出可用程序）  ALT+T 重命名标签  ALT+C 标签颜色")
            print("  :open / :openwith 打开方式对话框（也可 Edit 菜单）")
            print("  打开方式里按 A：把光标项设为当前文件后缀的关联（存 ~/.fileshredder_assoc.json）")
            print("      关联项下次置顶显示「★ 关联: 程序」，只存参数模板，目标运行时再拼")
            print("  打开方式支持批量（多选后一次打开）；「其他…」里输入名字即可筛选程序，Ctrl+F 重扫 PATH")
            print("  找不到程序？选「在我的 Linux 上查找软件…」或 Ctrl+O：浏览 $PREFIX/bin 等目录，手动挑可执行文件运行")
            print("  Ctrl+F 搜索：TAB 换范围（名称 / 名称+路径 / 文件内容），支持 * ? 通配")
            print("  :tab new|close|next|prev|list|1-9   :menu file   :dirprops 文件夹属性")
            print("  :opts 文件夹显示选项（隐藏文件/隐藏扩展名/文件夹优先/排序/大小·日期·权限列）")
            print("  文件图标: [Au]=sesx [Pr]=prproj [Ps]=psd [Idd]=indd [Idb]=indb [Ai]=ai [Fl]=fla")
            print("            🌐=html ▶=视频 🏔=图片 ♪=音频 ≡=表格 📦=压缩包 [docx]/[pptx]=文档")
            print("            △=PDF（Adobe 那个 A，Acrobat 红 #D70000）")
            print("            </>=源码（py/sh/js/c/cpp/rs/go/java…），🔗=Windows DLL/OCX，[M↓]=Markdown")
            print("            ☕=Java 包（jar/war/ear），类型列写 XX 源码 / Markdown 文档 / Java Package")
            print("  :opts →「列表显示类型描述列」打开后，名称右边多一列人话类型（Excel 工作簿/PNG 图片…）")
            print("  ? 键位帮助   :about:preferences 设置   :about:config 原表   q 退出")
            print("")
            print("  示例:")
            print("    python fileshredder.py /sdcard/Download")
            print("    python fileshredder.py ~/File-Shredder-TUI")
            print("    python fileshredder.py /sdcard/DCIM/Camera/IMG_001.jpg")
        except BrokenPipeError:
            pass
        sys.exit(0)

    start_note = ""
    if args:
        START_DIR, START_FILE, start_note = resolve_start_path(args[0])
        if START_DIR is None:
            # 整条路径都不可用（或参数为空），退回默认目录
            start_note = (start_note + "；已改用默认目录") if start_note else "参数为空，已改用默认目录"

    if not os.path.exists("/storage/emulated/0"):
        print("[!] 先执行 termux-setup-storage 授权存储")
        sys.exit(1)

    # 首次运行：把默认配置落盘，方便用 cat / vim 直接看和改
    if not os.path.exists(PREFS_FILE):
        ok = save_prefs()
        print(f"[*] 首次运行，已生成默认配置 {PREFS_FILE} ({'ok' if ok else '写入失败'})")
        if not ok:
            print("    目录不可写时设置只在本进程内生效")

    print("===== 镂空检测 + shell history + 启动路径 + :preferences 版 =====")
    if START_DIR:
        print(f"[*] 起始目录: {START_DIR}")
    if START_FILE:
        print(f"[*] 预选文件: {START_FILE}")
    if start_note:
        print(f"[!] {start_note}")
    print(f"[*] 启动路径策略: {PREFS.get('start_mode')} "
          f"({START_MODE_LABELS.get(PREFS.get('start_mode'), '?')})")
    print(f"[*] 配置文件: {PREFS_FILE}")
    print(f"[*] shell history 文件: {HISTORY_FILE}   (: 进入命令行后 ↑↓ 调取)")
    curses.wrapper(tui_main)
