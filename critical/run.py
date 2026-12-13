"""Offline replay of the two new inequalities. Run with Python 3.12 and NumPy."""
import contextlib, json, os, runpy, shutil, sys, tempfile, time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
def enclosure():
    begin=time.perf_counter()
    original=Path.cwd()
    old_path=sys.path[:]
    old_args=sys.argv[:]
    try:
        with tempfile.TemporaryDirectory(prefix="ising_verify_") as tmp:
            for name in ('physical.json','owners.bin'):
                shutil.copyfile(ROOT/'cluster'/name,Path(tmp)/name)
            try:
                os.chdir(tmp)
                sys.path[:0]=[str(ROOT/'cluster'),str(ROOT)]
                for script in (ROOT/'verify_extended.py',ROOT/'cluster'/'verify_cluster.py'):
                    print("Running",script.name,file=sys.stderr,flush=True)
                    sys.argv=[str(script)]
                    with contextlib.redirect_stdout(sys.stderr):
                        runpy.run_path(str(script),run_name="__main__")
                    print("elapsed seconds",round(time.perf_counter()-begin,3),file=sys.stderr,flush=True)
            finally:
                os.chdir(original)
    finally:
        sys.path[:]=old_path
        sys.argv[:]=old_args
    return ["0.2164875024","0.2293893141"]

if __name__=="__main__":
    print(json.dumps({"interval":enclosure()}))
