"""Optional rebuild of the physical rows from the included Qiu snapshot."""
import sys,os,runpy,tempfile
from pathlib import Path
if not __debug__:
    raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parent
where=Path.cwd()
r='443/280' if sys.argv[1:]==['--first'] else '2321/1467'
expected=root if r=='443/280' else root/'cluster'
with tempfile.TemporaryDirectory(prefix='cubic_inputs_') as scratch:
    try:
        os.chdir(scratch)
        sys.argv=['generate.py',r]
        runpy.run_path(str(root/'generate.py'),run_name='__main__')
        for f in ['owners.bin','physical.json']:
            assert (expected/f).read_bytes()==Path(f).read_bytes()
            print('PASS regenerated',r,f)
    finally:
        os.chdir(where)
