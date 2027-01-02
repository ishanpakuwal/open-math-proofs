import sys
sys.setrecursionlimit(1000000)
def sqf_end(s):
    n=len(s)
    for p in range(1,n//2+1):
        if s[n-2*p:n-p]==s[n-p:]: return False
    return True
forb={'010','020'}
s=[]
import random
random.seed(int(sys.argv[1]))
def rec(T):
    if len(s)>=T: return True
    cs=list('012'); random.shuffle(cs)
    for c in cs:
        s.append(c)
        if ''.join(s[-3:]) not in forb and sqf_end(s) and rec(T): return True
        s.pop()
    return False
rec(int(sys.argv[2]))
print(''.join(s))
