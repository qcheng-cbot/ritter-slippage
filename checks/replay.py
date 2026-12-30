"""Replay every project module in small topologically ordered batches.

Use "lake env python3 checks/replay.py" for a complete serial run.
Individual batches need precisely their Lean dependencies and may also be
rechecked independently. The final census checks the full list of sources
and the recorded predecessor and declaration sets. Run after a clean build.
"""
from collections import Counter
from pathlib import Path
import hashlib,os,re,subprocess,sys,time

if not __debug__:
    raise RuntimeError("Enable assertions.")
root=Path(__file__).resolve().parent.parent
os.chdir(root)
out=Path("logs/batches")
out.mkdir(exist_ok=True,parents=True)
target=Path(".lake/build/lib/lean")
sources={'.'.join(p.with_suffix('').parts):p for p in [Path("Impact.lean"),*sorted(Path("Impact").rglob("*.lean"))]}
deps={k:re.findall(r"^import +(Impact[\w.]*)\s*$",v.read_text(),re.M) for k,v in sources.items()}
plan={}
done=set()
def add(tag,*roots):
    ls=[]
    def take(n):
        if n not in done:
            for dep in deps[n]:take(dep)
            ls.append(n)
            done.add(n)
    for k in roots:take("Impact."+k if k else "Impact")
    if ls:
        assert tag not in plan
        plan[tag]=ls

add("guard","Rank.Guard")
add("profile","Gap.Trial")
add("kernel","Gap.WitnessData")
add("words","Cone.Row")
add("analytic","Gap.Result","Rank.Global","Rank.Reuse")
for i in range(19):add("graph%02d"%i,"Gap.WitnessPart"+str(i))
add("chain","Gap.Witness")
add("lower","Witness","Fine.Table")
for i in range(0,16,4):add("fine%02d"%i,*("Fine.Part"+str(j)for j in range(i,i+4)))
add("direct","Fine.Direct")
add("computable","Fast.Summary","Accuracy","Fast.Count","Explicit","Continuity")
add("rates","Rate.Consequence")
add("variation","Whole.Stronger","Whole.Ordinary","Bins.Blocks")
add("regularity","Phase.Results","Clock.Results","Relax.Maximum","Finite.Results",
    "Nonattainment","Speed","Illustration")
add("mesh","Floor.Series")
add("weave","Weave.Detail")
add("lag","Lag.Edge")
add("market","Horizon.Time")
labels=sorted(k.split('.')[2][1:] for k in sources if re.fullmatch(r"Impact\.Sheets\.C[a-z0-9]\.Matrix",k))
for c in labels:
    p="Sheets.C"+c+"."
    add("sites"+c,p+"Sites")
    add("fac"+c,p+"Factors")
    for k in range(0,13,2):
        add("check"+c+str(k),*(p+"Test"+str(i) for i in range(k,min(k+2,13))))
    add("matrix"+c,p+"Matrix")
    for k in range(0,10,2):add("panel"+c+str(k),p+"Panel"+str(k),p+"Panel"+str(k+1))
    add("views"+c,p+"Views")
add("beta","Sheets.C0.BetaCheck","Sheets.C0.Pledge")
for i in range(0,8,2):add("caps"+str(i),"Sheets.C0.Cap"+str(i),"Sheets.C0.Cap"+str(i+1))
if "Impact.Sheets.Control" in sources:
    add("outside","Sheets.C0.Bound")
    add("cover","Sheets.TilePlan")
    for c in labels:add("cert"+c,"Sheets.C"+c+".Proof")
    n=sum(bool(re.fullmatch(r"Impact\.Sheets\.Range\d+",k)) for k in sources)
    for k in range(n):add("price%02d"%k,"Sheets.Range"+str(k))
    add("top","","Horizon.Answer","Horizon.Examples","Horizon.Classifier")
    add("extended",*(n.removeprefix('Impact.') for n in sorted(set(sources)-done)))
    assert done==set(sources),done.symmetric_difference(sources)

def imported(tag):
    visit=set()
    def walk(n):
        if n not in visit:
            for k in deps[n]:walk(k)
            visit.add(n)
    for m in plan[tag]:walk(m)
    return visit-set(plan[tag])

def signature(tag):
    # Include every local transitive ancestor and both checking programs.
    h=hashlib.sha256()
    for path in [Path(__file__),Path("checks/Slice.lean"),Path("lean-toolchain"),
                 Path("lake-manifest.json"),*(sources[n] for n in sorted(imported(tag)|set(plan[tag])))]:
        h.update(path.name.encode()+b"\0")
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()

def output(tag):return out/(tag+".log")

def run(tag):
    start=time.monotonic()
    temp=out/(tag+".part")
    print("Checking",tag,len(plan[tag]),"modules",flush=True)
    for m in imported(tag)|set(plan[tag]):
        p=target/sources[m].with_suffix('.olean')
        assert p.is_file(),p
    sig=signature(tag)
    env=dict(os.environ,LEAN_ABORT_ON_PANIC="1")
    with temp.open("w")as f:
        cmd=["lean","-s","65536","--run","checks/Slice.lean",*plan[tag]]
        print("SHA256",sig,file=f,flush=True)
        proc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
    if proc.returncode!=0:
        print(temp.read_text()[-2000:],flush=True)
        raise SystemExit("Error in "+tag+" ("+str(proc.returncode)+")")
    assert sig==signature(tag)
    assert temp.read_text().strip().endswith("Replay successful.")
    temp.replace(output(tag))
    print("Pass",tag,round(time.monotonic()-start,2),"s",flush=True)

def summary():
    loaded=set()
    all_names=set()
    all_excluded=set()
    proofs=skip=0
    for tag,lst in plan.items():
        txt=output(tag).read_text()
        assert txt.startswith("SHA256 "+signature(tag)+"\n") and txt.rstrip().endswith("Replay successful."),tag
        def names(prefix):
            return re.findall("^"+prefix+r" (.+)$",txt,re.M)
        uses=set(names("USES"))
        assert uses==imported(tag) and uses<=loaded,(tag,uses^imported(tag))
        mods=re.findall(r"^MODULE (\S+) (\d+)$",txt,re.M)
        assert [s for s,n in mods]==lst and loaded.isdisjoint(lst)
        loaded.update(lst)
        adds,duplicates,exclusions=names("ADD"),names("DUP"),names("SKIP")
        inserted=set(adds)
        nm,na,np,ns=map(int,names("TOTAL")[0].split())
        assert len(mods)==nm and len(inserted)==len(adds)==na
        assert len(exclusions)==ns
        assert sum(int(n)for s,n in mods)==len(adds)+len(duplicates)
        all_names.update(inserted)
        assert set(duplicates)<=all_names,(tag,set(duplicates)-all_names)
        all_excluded.update(exclusions)
        proofs+=np
        skip+=ns
        print(tag,nm,"modules,",na,"replayed or excluded by the kernel API,",np,"theorems,",ns,"excluded")
    assert "top" in plan and loaded==set(sources)
    assert all_excluded<=all_names
    assert "Impact.Ritter.refined_enclosure" in all_names
    assert "Impact.Ritter.exact" in all_names
    assert "Impact.Horizon.answer" in all_names
    assert "Impact.Ritter.lag_edge" in all_names
    assert "Impact.Detail.exact_series" in all_names
    print(len(loaded),"modules,",len(all_names),"distinct project declarations,",proofs,"theorem entries")
    print(skip,"unsafe or partial entries excluded by Lean.Replay. No theorem excluded.")
    print("Replay successful.")

if __name__=="__main__":
    args=sys.argv[1:]
    if args==["--list"]:
        for k,v in plan.items():print(k,len(v),v[-1])
    elif args==["--summary"]:summary()
    else:
        for tag in args or plan:run(tag)
        if not args:summary()

