import itertools, sys
sys.setrecursionlimit(10000)
def sqfree(s):
    n=len(s)
    return not any(s[i:i+p]==s[i+p:i+2*p] for p in range(1,n//2+1) for i in range(n-2*p+1))
def words(L,forb):
    return [''.join(w) for w in itertools.product('012',repeat=L) if sqfree(''.join(w)) and not any(f in ''.join(w) for f in forb)]
def longest_avoiding(forb,cap=300):
    best=0
    def rec(s):
        nonlocal best
        best=max(best,len(s))
        if len(s)>=cap: return True
        for c in '012':
            t=s+c
            n=len(t)
            if any(t[n-2*p:n-p]==t[n-p:] for p in range(1,n//2+1)): continue
            if any(t.endswith(f) for f in forb): continue
            if rec(t): return True
        return False
    return rec(''), best
f={'0':'A','1':'B','2':'CDJBABCJ'}
img=lambda w:''.join(f[c] for c in w)
for name,forb in [('S1 {aba,cbc} (vtm)',['010','212']),('S2 {aba,aca}',['010','020'])]:
    bad=[w for L in range(1,5) for w in words(L,forb) if not sqfree(img(w))]
    print(name,'length<=4 words with square image:',bad)
    print('  f(21012) square-free?',sqfree(img('21012')),' 21012 avoidable?',longest_avoiding(forb+['21012']))
# facts used in the proof
print('S1 all other sqfree length-3 words unavoidable:',[ (u,longest_avoiding(['010','212',u])) for u in words(3,['010','212'])])
print('S2 all other sqfree length-3 words unavoidable:',[ (u,longest_avoiding(['010','020',u])) for u in words(3,['010','020'])])
print('S2 abca/acba unavoidable:',longest_avoiding(['010','020','0120']),longest_avoiding(['010','020','0210']))
