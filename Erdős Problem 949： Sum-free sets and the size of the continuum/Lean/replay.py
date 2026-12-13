from pathlib import Path
import subprocess,os,concurrent.futures
names=sorted('.'.join(p.with_suffix('').parts) for p in Path('.').rglob('*.lean') if '.lake' not in p.parts)
def check(batch):
    n=batch[0]
    cmd=['leanchecker','--verbose',n]
    code=None
    if any(m.startswith(n+'.') for m in names):
        # The CLI expands prefixes. Invoke the same LeanChecker entry point for one exact name.
        cmd=['lean','--stdin']
        code=f'''import LeanChecker
open Lean
#eval do
  replayFromImports (String.toName "{n}")
  IO.println "replaying {n}"
'''
    p=subprocess.run(cmd,input=code,env=dict(os.environ,LEAN_NUM_THREADS='3'),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout,flush=True)
        raise RuntimeError((batch,p.returncode))
    got={s.strip()[10:] for s in p.stdout.splitlines() if s.startswith('replaying ')}
    if not set(batch)<=got:
        print(p.stdout,flush=True)
        raise ValueError(set(batch)-got)
    return batch
with concurrent.futures.ThreadPoolExecutor(18) as pool:
    for batch in pool.map(check,[[n] for n in names]):
        print('\n'.join('PASS '+s for s in batch),flush=True)
print('REPLAYED',len(names))
