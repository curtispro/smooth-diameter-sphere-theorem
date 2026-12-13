"""Run lake env python3 verify_and_replay.py after fetching the pinned dependencies."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import os, subprocess, hashlib, tempfile, re, sys

os.chdir(Path(__file__).resolve().parent)
version = subprocess.check_output(['lean','--version'],text=True).strip()
if 'version 4.24.0,' not in version: raise SystemExit('Use Lean 4.24.0')
def imports(p): return set(re.findall(r'^import Formal[.](\w+)',p.read_text(),re.M))
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='diameter-') as d:
    out=Path(d)
    (out/'Formal').mkdir()
    env=dict(os.environ)
    # Even a checkout with an old Lake build must use only the fresh project objects.
    project = Path('.lake/build/lib/lean').resolve()
    external = [p for p in env.get('LEAN_PATH','').split(os.pathsep)
                if p and Path(p).resolve() != project]
    env['LEAN_PATH']=os.pathsep.join([str(out),*external])
    def compile_one(p):
        before = digest(p)
        cmd=['lean','-j2','-DwarningAsError=true','-o',str(out/p.with_suffix('.olean')),str(p)]
        r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,text=True)
        if r.returncode or before!=digest(p):raise RuntimeError(f'{p} failed or changed during build\n{r.stdout}')
        return before,r.stdout
    done={}
    running={}
    jobs=int(os.environ.get('AUDIT_JOBS','3'))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while True:
            sources={p.stem:p for p in Path('Formal').glob('*.lean')}
            if any(m not in sources or digest(sources[m]) != done[m][0] for m in done):
                raise RuntimeError('Changed a completed module')
            batch=[p for m,p in sources.items() if m not in done and m not in running and imports(p)<=done.keys()]
            def weight(p):return sum(p.stem in imports(s) for s in sources.values())
            for p in sorted(batch,key=weight,reverse=True)[:jobs-len(running)]:
                running[p.stem]=pool.submit(compile_one,p)
            if not running:
                if set(done)!=set(sources):raise RuntimeError('Missing dependency or cyclic imports')
                break
            fs,_=wait(running.values(),return_when=FIRST_COMPLETED)
            for m in list(running):
                if running[m] in fs:
                    done[m]=running.pop(m).result()
                    print('Checked',len(done),m,flush=True,file=sys.stderr)
    if set(sources)!=imports(Path('Audit.lean')):raise RuntimeError('Audit does not cover all files')
    sha,result=compile_one(Path('Audit.lean'))
    print(version)
    print(f'{len(sources)} modules from source, all warnings fatal')
    for n in sorted(sources):
        a,b=done[n]
        assert digest(sources[n])==a
        print(a,sources[n])
        print('OK',sources[n])
        print(b)
    print(sha,'Audit.lean')
    print(result)
    if f'PASS {len(sources)} modules,' not in result:raise RuntimeError('Missing aggregate result')
    print('All local proof files compiled from scratch. This verifies the specified Lean theorems with their stated hypotheses. See README.md.')

    # Additional checks on the same fresh objects. No changes to Formal/.
    for name in ('RefereeBand','RefereeAlternation','RefereeAssembly','RefereeIdentity',
                 'RefereeInstability','RefereeConclusion','ReviewAudit','Review'):
        src = Path(name + '.lean')
        h, log = compile_one(src)
        print(h,src)
        print(log)
        if name == 'ReviewAudit' and 'PASS 6 review modules,' not in log:
            raise RuntimeError('Missing second audit result')
    print('Verified the two sets of modules. Read the explicit argument of both_of_exoticDPR.')
    sys.stdout.flush()
    check = subprocess.run(["bash", "replay.sh", str(out.resolve())], env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(check.stdout, end="")
    check.check_returncode()
    if "PANIC" in check.stdout or "PASS: 6223 declarations" not in check.stdout:
        raise RuntimeError("Kernel replay did not complete cleanly")
