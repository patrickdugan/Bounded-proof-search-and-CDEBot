"""Windows x64 job wrapper. Usage: python bounded.py seconds MiB cores command [args ...]."""
import ctypes as c
import json
import os
import subprocess
import sys
import time
from ctypes import wintypes as w

if sys.argv[1] == "--child":
    # Do not start work until the parent has installed the job limits.
    if sys.stdin.read(1) != "x":
        sys.exit(1)
    child = subprocess.Popen(sys.argv[2:])
    result = child.wait()
    # PROCESS_MEMORY_COUNTERS.PeakWorkingSetSize is the Windows process RSS high-water mark.
    counters = c.create_string_buffer(72)
    if c.windll.psapi.GetProcessMemoryInfo(w.HANDLE(child._handle), counters, len(counters)):
        print("peakProcessRSSBytes=" + str(c.c_uint64.from_buffer(counters, 8).value), flush=True)
    sys.exit(result if result < 2**31 else result - 2**32)

assert os.name == "nt" and c.sizeof(c.c_void_p) == 8
seconds, mib, cores = map(int, sys.argv[1:4])
k = c.WinDLL("kernel32", use_last_error=True)
k.CreateJobObjectW.restype = w.HANDLE
job = w.HANDLE(k.CreateJobObjectW(None, None))
def check(ok):
    if not ok:
        raise c.WinError(c.get_last_error())

# JOBOBJECT_EXTENDED_LIMIT_INFORMATION, Win64. Limit flags at offset 16,
# affinity at 48, job commit limit at 120. Also kill the job on handle close.
info = c.create_string_buffer(144)
c.c_uint32.from_buffer(info, 16).value = 0x2000 | 0x200 | 0x10
offset = int(os.environ.get("CDE_CPU_OFFSET", "0"))
c.c_uint64.from_buffer(info, 48).value = ((1 << cores) - 1) << offset
c.c_uint64.from_buffer(info, 120).value = mib << 20
check(k.SetInformationJobObject(job, 9, info, len(info)))
start = time.perf_counter()
p = subprocess.Popen([sys.executable, __file__, "--child", *sys.argv[4:]], stdin=subprocess.PIPE)
check(k.AssignProcessToJobObject(job, w.HANDLE(p._handle)))
try:
    p.communicate(b"x", timeout=seconds)
    code = p.returncode
except subprocess.TimeoutExpired:
    check(k.TerminateJobObject(job, 124))
    p.wait()
    code = 124
check(k.QueryInformationJobObject(job, 9, info, len(info), None))
print(json.dumps(dict(command=sys.argv[4:], seconds=round(time.perf_counter()-start, 3),
                      exit=code, timeout=seconds, cores=cores, offset=offset, jobMiB=mib,
                      peakJobCommitBytes=c.c_uint64.from_buffer(info, 136).value)), flush=True)
sys.exit(code if code < 2**31 else code - 2**32)
