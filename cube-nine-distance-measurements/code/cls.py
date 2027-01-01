import numpy as np, itertools
V=[(v&1,(v>>1)&1,(v>>2)&1) for v in range(8)]
pairs=list(itertools.combinations(range(8),2)); pid={p:i for i,p in enumerate(pairs)}
syms=[]
for perm in itertools.permutations(range(3)):
    for flip in itertools.product((0,1),repeat=3):
        m=[]
        for v in range(8):
            w=[V[v][perm[k]]^flip[k] for k in range(3)]; m.append(w[0]+2*w[1]+4*w[2])
        syms.append([pid[tuple(sorted((m[a],m[b])))] for a,b in pairs])
dep=np.load('dep.npy').astype(int)
seen=set(); reps=[]
for d in dep:
    key=tuple(sorted(d))
    if key in seen: continue
    orb={tuple(sorted(s[i] for i in d)) for s in syms}
    seen|=orb; reps.append(min(orb))
print('syms',len(syms),'classes',len(reps),'check orbit sum',len(seen))
np.save('reps.npy',np.array(reps))
