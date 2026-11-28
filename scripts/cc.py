import subprocess,sys,time,os
n=int(sys.argv[1]); d=12; budget=float(sys.argv[2]); step=128
st=f'./cc_{n}.txt'
done=0; best=0; cnt=0
if os.path.exists(st):
    a=open(st).read().split(); done=int(a[0]); best=int(a[1]); cnt=int(a[2])
start=time.time()
while done<4096 and time.time()-start<budget:
    o=subprocess.run(['./count_chunk',str(n),str(d),str(done),str(done+step)],capture_output=True,text=True).stdout.split()
    b,c=int(o[0]),int(o[1])
    if b>best: best,cnt=b,c
    elif b==best: cnt+=c
    done+=step
    open(st,'w').write(f"{done} {best} {cnt}\n")
print(f"n={n}: chunks done {done}/4096, Omega so far {best}, count of maximal strings so far {cnt}")
