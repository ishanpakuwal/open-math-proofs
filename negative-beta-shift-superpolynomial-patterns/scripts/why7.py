W=set(l.split()[0] for l in open('witnesses_n7.txt') if not l.startswith('#'))
n=7
for l in open('int7.txt'):
    p=[int(t)+1 for t in l.split()]; s=''.join(map(str,p))
    if s in W: continue
    print('pattern',s)
    # digits: threshold t = number of positions with digit 1 = top-t ranks
    for t in range(0,n+1):
        d=[1 if p[i]>n-t else 0 for i in range(n)]
        rs=[]
        for i in range(n-1):
            for j in range(n-1):
                if p[i]<p[j] and d[i]==d[j] and p[i+1]<p[j+1]:
                    rs.append(f"same digit: x{i}<x{j} but x{i+1}<x{j+1}")
        # digit-0 pair followed by big-small? also x_{n-1} constraints skipped
        print('  t=%d digits %s: %s'%(t,''.join(map(str,d)),rs[0] if rs else 'NO same-digit violation'))
