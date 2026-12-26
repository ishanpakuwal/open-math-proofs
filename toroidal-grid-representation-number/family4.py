"""Families of 3-uniform words for C_4 x C_n.
Even n: W_n = B_0 ... B_{n/2-1}, block B_t = letters (ROWS[p], (2t + OFFS[p]) mod n), p = 0..23.
Odd n:  W_n = Y X_2 ... X_k with k = (n-3)/2, where X_j = letters (ROWS[p], (2j + 1 + OFFS[p]) mod n)
        and Y is a fixed 60-letter word (row:column, columns mod n) found by SAT."""
import sys
ROWS=[3,0,0,0,2,3,1,0,2,2,3,2,2,3,0,1,1,2,0,1,1,1,3,3]
OFFS=[4,2,1,3,2,2,2,2,3,1,1,2,0,5,0,3,1,1,1,0,2,1,3,2]
def word(n):
    assert n%2==0
    return [f'{ROWS[p]}{(2*t+OFFS[p])%n}' for t in range(n//2) for p in range(24)]

Y="3:4 2:2 2:3 2:1 0:2 0:3 3:2 2:4 1:2 2:0 2:2 0:1 0:2 0:0 3:1 1:1 2:1 0:1 1:0 1:3 1:2 3:3 1:1 3:2 2:3 0:4 0:3 3:5 3:6 3:7 3:4 0:5 0:6 2:5 3:5 1:4 1:5 0:4 3:3 0:2 0:5 1:3 0:3 2:2 2:4 1:4 2:6 1:6 2:3 1:2 1:3 3:4 0:4 2:5 2:4 1:5 3:6 3:5 1:4 3:8".split()
def word_odd(n):
    assert n%2==1
    k=(n-3)//2
    w=[f"{a}{int(b)%n}" for a,b in (y.split(':') for y in Y)]
    w+=[f'{ROWS[p]}{(2*j+1+OFFS[p])%n}' for j in range(2,k+1) for p in range(24)]
    return w
def word_any(n):
    return word(n) if n%2==0 else word_odd(n)
