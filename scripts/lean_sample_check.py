import random,subprocess,time,os,sys
budget=float(sys.argv[1]) if len(sys.argv)>1 else 100
start=time.time()
Ms=[44,45,46,47,48,49]
random.seed(2026)
def load(M):
    d={}
    for l in open(f'../reach_{M}.txt'):
        a=l.split(); d[int(a[0])]=(int(a[1]),int(a[2]))
    return d
summary=[]
for M in Ms:
    ref=load(M)
    nz=[i for i,v in ref.items() if v[0]>0]; zz=[i for i,v in ref.items() if v[0]==0]
    sample=random.sample(nz,40)+random.sample(zz,20)
    out=f'lres_{M}.txt'
    done={}
    if os.path.exists(out):
        for l in open(out):
            a=l.split(); done[int(a[0])]=(a[1],a[2])
    for idx in sample:
        if idx in done: continue
        if time.time()-start>budget: break
        r=subprocess.run(['curling_rot','rotchunk',str(M),'12',str(idx),str(idx+1)],capture_output=True,text=True).stdout.split()
        with open(out,'a') as f: f.write(f"{r[0]} {r[1]} {r[2]}\n")
        done[idx]=(r[1],r[2])
    ok=sum(1 for i,v in done.items() if i in ref and (int(v[0]),int(v[1]))==ref[i])
    bad=[i for i,v in done.items() if i in ref and (int(v[0]),int(v[1]))!=ref[i]]
    rot=sum(int(v[0]) for v in done.values())
    summary.append(f"M={M}: Lean-verified chunks {len(done)}/60 (identical {ok}, mismatches {len(bad)}), rotten strings seen by Lean in them: {rot}")
print("\n".join(summary))
