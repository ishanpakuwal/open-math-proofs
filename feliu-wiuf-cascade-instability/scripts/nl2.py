exec(open('nl.py').read().split("for n,etas in")[0])
for n,e in [(3,'1'),(3,'100'),(6,'1'),(10,'1')]:
    mn,res,ev,d=run(n,[mp.mpf(e)]*(n-2))
    print(n,e,'minconc',mp.nstr(mn,4),'res',mp.nstr(res,3),'dim',d,[mp.nstr(z,6) for z in ev[:2]],flush=True)
