"""Numerical checks for the twin/reciprocal composition (Havel, arXiv 2204.08089, Part IV).
Gram matrices are of the bivectors AB x CD, AC x BD, AD x BC (the paper's G_int).
Run: python3 -I check.py"""
import numpy as np

def Qs(G):
    g11, g12, g13 = G[0]; g22, g23 = G[1][1:]; g33 = G[2][2]
    t = g11 + g22 + g33
    return np.array([t - 2*g12 - 2*g13 + 2*g23, t + 2*g12 + 2*g13 + 2*g23,
                     t + 2*g12 - 2*g13 - 2*g23, t - 2*g12 + 2*g13 - 2*g23]) / 4

def twin(G):
    A1, A2, A3, A4 = np.sqrt(Qs(G))
    H = G.copy()
    H[0, 1] = H[1, 0] = A1*A4 - A2*A3
    H[0, 2] = H[2, 0] = A1*A3 - A2*A4
    H[1, 2] = H[2, 1] = A3*A4 - A1*A2
    return H

def f(G):  # twin, then reciprocal (inverse Gram matrix)
    return np.linalg.inv(twin(G))

def cross(u, v): return np.cross(u, v)

def gram(A, B, C, D):
    b = [cross(B-A, D-C), cross(C-A, D-B), cross(D-A, C-B)]
    return np.array([[x @ y for y in b] for x in b])

# 1. face areas: |AB x AC|^2 = Q1 etc., and the twin's areas are S/2 - A
rng = np.random.default_rng(0)
A, B, C, D = rng.normal(size=(4, 3))
G = gram(A, B, C, D)
faces = [cross(B-A, C-A), cross(B-A, D-A), cross(C-A, D-A), cross(C-B, D-B)]
print("face check", np.allclose([x @ x for x in faces], Qs(G)))
a = np.sqrt(Qs(G)); S = a.sum()
print("twin areas check", np.allclose(np.sqrt(Qs(twin(G))), np.abs(S/2 - a)))

# 2. a random orbit, up to scale, runs off to a degenerate (flat) tetrahedron
H = G / np.trace(G)
for k in range(6):
    H = f(H); H = H / np.trace(H)
    ev = np.linalg.eigvalsh(H)
    print("step", k+1, "smallest/largest eigenvalue", ev[0] / ev[-1])

# 3. the fixed tetrahedron P0 = [[5,3,0],[3,5,0],[0,0,4]]: f(P0) = P0/16, and the
#    derivative of f o f at P0 has eigenvalues 8/5 and 5/8
P0 = np.array([[5., 3, 0], [3, 5, 0], [0, 0, 4]])
print("f(P0)*16 =", f(P0) * 16)
def vec(M): return np.array([M[0,0], M[0,1], M[0,2], M[1,1], M[1,2], M[2,2]])
def mat(v): return np.array([[v[0], v[1], v[2]], [v[1], v[3], v[4]], [v[2], v[4], v[5]]])
h = 1e-6; J = np.zeros((6, 6))
for i in range(6):
    e = np.zeros(6); e[i] = h
    J[:, i] = (vec(f(f(P0 + mat(e)))) - vec(f(f(P0 - mat(e))))) / (2*h)
print("eigenvalues of D(f o f) at P0:", np.round(sorted(np.linalg.eigvals(J).real), 6))

# 4. the tetrahedra used in the Lean proof: Gram = [[5,3,s],[3,5,s],[s,s,4+s^2/4]], volume*6 = 2
for s in [0.0, 0.3, -1.1]:
    T = [np.zeros(3), np.array([-1, .5, -s/8-1]), np.array([-1, -.5, s/8-1]), np.array([-2., 0, 0])]
    print(s, gram(*T).round(6).tolist(), (T[1]-T[0]) @ cross(T[2]-T[0], T[3]-T[0]))
