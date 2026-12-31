# check the family d^(L-1)(d+1) for all bases b<=40, d with (b-1)|d^2, 0<d<b-1, L<=12
def digs(x,b):
    r=[]
    while x: r.append(x%b); x//=b
    return r[::-1]
def mono(x,b):
    d=digs(x,b); return all(d[i]<=d[i+1] for i in range(len(d)-1))
bad=0
for b in range(3,41):
    for d in range(1,b-1):
        if d*d%(b-1): continue
        for L in range(1,13):
            n=d*(b**L-1)//(b-1)+1
            if not (mono(n,b) and mono(n*n,b)): bad+=1; print("fail",b,d,L)
print("family failures:",bad)
