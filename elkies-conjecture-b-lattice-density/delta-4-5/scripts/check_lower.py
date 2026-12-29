"""Delta_4(5) >= 7/10: S = {x in Z^4 : x1 + 2 x2 + 6 x3 + 8 x4 mod 20 in R}, |R| = 14.
Every point of S has at most 5 of its 8 unit neighbours in S (exact check over residues),
and S is a union of 14 of the 20 cosets of the kernel (the map x -> sum c_i x_i mod 20 is onto,
since c_1 = 1), so its density is 14/20 = 7/10."""
m = 20; c = (1, 2, 6, 8); R = {2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19}
steps = [(s * ci) % m for ci in c for s in (1, -1)]
degs = [sum(((r + st) % m) in R for st in steps) for r in sorted(R)]
assert max(degs) <= 5, degs
print("max degree", max(degs), "density", len(R), "/", m)
