import subprocess,sys
for k in range(2,int(sys.argv[1])+1):
    res=[]
    for n in range(2,12*k+1,2):
        o=subprocess.run(["python3","ham.py",str(k),str(n),"100"],capture_output=True,text=True).stdout.split()
        res.append((n,o[2]))
    feas=[n for n,s in res if s in("OPTIMAL","FEASIBLE")]; unk=[n for n,s in res if s=="UNKNOWN"]
    print(k,"feasible:",feas,"unknown:",unk,flush=True)
