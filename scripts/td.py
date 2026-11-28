import subprocess,sys,time,os,json
n=int(sys.argv[1]); d=12; budget=float(sys.argv[2]); step=128
st=f'./td_{n}.json'
if os.path.exists(st): S=json.load(open(st))
else: S={'done':0,'dist':[0]*3000}
start=time.time()
while S['done']<4096 and time.time()-start<budget:
    i=S['done']
    o=subprocess.run(['./tdist',str(n),str(d),str(i),str(i+step)],capture_output=True,text=True).stdout.split()
    b=int(o[0]); vals=[int(x) for x in o[1:]]
    for t,v in enumerate(vals): S['dist'][t]+=v
    S['done']+=step
    json.dump(S,open(st,'w'))
print(f"n={n}: chunks {S['done']}/4096")
