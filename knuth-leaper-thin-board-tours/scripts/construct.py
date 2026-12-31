"""Build the {1,2k}-leaper circuit on the (2k+1) x 12k board from template.json and check it.
Usage: python3 construct.py KMAX   (checks k = 3..KMAX)
Cell (x, y): column x in [0, 12k), row y in [0, 2k]. q = 2k, class c = x mod q, block t = x div q (0..5).
Template codes per cell: 7 -> (x-q, y-1), 1 -> (x-q, y+1), 9 -> (x+q, y-1), 3 -> (x+q, y+1),
L -> (x-1, q-y), R -> (x+1, q-y) (L, R only in rows 0 and q).
Class type: 'first' if c = 0, 'last' if c = q-1, else 'middle'.
Row type: rows 0,1,2 -> template rows 0,1,2; rows q-2,q-1,q -> template rows 6,7,8; others -> bulk row (template row 4 or 3 by parity, identical codes)."""
import json, sys, os
T = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "template.json")))
def edges(k):
    q = 2*k; n = 12*k; F = set()
    for x in range(n):
        c, t = x % q, x // q
        ct = 'first' if c == 0 else ('last' if c == q-1 else 'middle')
        for y in range(q+1):
            ys = y if y <= 2 else (y-q+8 if y >= q-2 else (4 if y % 2 == 0 else 3))
            for ch in T[f"{ct},{ys},{t}"]:
                u = {'7': (x-q, y-1), '1': (x-q, y+1), '9': (x+q, y-1), '3': (x+q, y+1),
                     'L': (x-1, q-y), 'R': (x+1, q-y)}[ch]
                F.add(tuple(sorted(((x, y), u))))
    return F
def is_ham(k, F):
    q = 2*k; n = 12*k; N = n*(q+1); adj = {}
    for a, b in F:
        dx, dy = abs(a[0]-b[0]), abs(a[1]-b[1])
        assert (dx, dy) in ((1, q), (q, 1)), "not a leaper move"
        for p in (a, b): assert 0 <= p[0] < n and 0 <= p[1] <= q, "off board"
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    assert len(adj) == N and all(len(v) == 2 for v in adj.values()), "not 2-regular"
    start = (0, 0); prev, cur, steps = None, start, 0
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        prev, cur, steps = cur, nxt, steps+1
        if cur == start: break
    return steps == N
if __name__ == "__main__":
    for k in range(3, int(sys.argv[1])+1):
        print(k, "Hamiltonian circuit" if is_ham(k, edges(k)) else "FAIL")
