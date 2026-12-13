import re,pathlib,subprocess,sys,concurrent.futures,graphlib,hashlib
files={str(p)[:-5].replace("/","."):p for p in pathlib.Path(".").rglob("*.lean") if ".lake" not in p.parts}
g=graphlib.TopologicalSorter()
for n,p in files.items():
 deps=re.findall(r"(?m)^(?:public |private |meta )*import ([.\w]+)",p.read_text(encoding="utf-8-sig"))
 g.add(n,*(d for d in deps if d in files))
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p,flush=True)
g.prepare()
def job(n):
 p=files[n];o=p.with_suffix(".olean")
 args=["lean","-j5"]
 if n.startswith("Erdos1127."):args+=["-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
 result=subprocess.run(args+["-o",str(o),str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 msg=result.stdout
 if result.returncode or "sorryAx" in msg or "declaration uses " + chr(96)+"sorry" in msg:
  print(msg,flush=True);raise RuntimeError(n)
 print("built "+n+"\n"+"\n".join(l for l in msg.splitlines() if "depends on axioms" in l),flush=True)
with concurrent.futures.ThreadPoolExecutor(10) as pool:
 f={}
 while g.is_active():
  for n in g.get_ready():f[pool.submit(job,n)]=n
  for t in concurrent.futures.wait(f,return_when=concurrent.futures.FIRST_COMPLETED).done:
   t.result();g.done(f.pop(t))
print("VERIFIED",len(files))
