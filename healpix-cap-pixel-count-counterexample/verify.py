# Certified lower bounds for I_{H_N}: number of HEALPix pixels (N_side = 2^l) whose
# interior contains a point of the boundary circle of one spherical cap.
# Conjecture 1 of Ferizovic-Hofstadler-Mastrianni (arXiv 2203.07552): I = 2^(3+l) = 8 N_side.
# For each pixel we keep a point on the circle that stays in the same pixel under
# perturbations of size 1e-8 in 6 directions (so it lies in the pixel interior, far from
# floating-point ambiguity, which is ~1e-15 here).
import numpy as np, healpy as hp
def circle(w,t,M):
    w=np.asarray(w,float); w/=np.linalg.norm(w)
    a=np.array([1.,0,0]) if abs(w[0])<0.9 else np.array([0,1.,0])
    u=np.cross(w,a);u/=np.linalg.norm(u);v=np.cross(w,u)
    th=np.linspace(0,2*np.pi,M,endpoint=False); s=np.sqrt(1-t*t)
    return t*w+s*(np.cos(th)[:,None]*u+np.sin(th)[:,None]*v)
def certified(nside,w,t,M):
    P=circle(w,t,M); pix=hp.vec2pix(nside,*P.T)
    good=np.ones(M,bool); eps=1e-8
    for d in np.vstack([np.eye(3),-np.eye(3)]):
        Q=P+eps*d; Q/=np.linalg.norm(Q,axis=1)[:,None]
        good&= hp.vec2pix(nside,*Q.T)==pix
    return len(np.unique(pix[good])), len(np.unique(pix))
cases=[ # (l, normal w, offset t)  cap C = {x : <x,w> >= t}
 (0,(-3,-3,-4),0.0),
 (1,(-4,-1,-2),0.0),
 (2,(-4,-2,-3),0.0),
 (3,(-0.5679213317636131,0.5653934655824284,0.5981601708610624),0.04241925836611717),
 (4,(-0.5786102293430591,0.5212334606173434,0.6273164130105644),-0.02788108286345282),
 (5,(-0.574481981949425,-0.5425817462098111,-0.6128421502274242),-0.00012855428705821543),
 (6,(-0.5509252501932267,-0.5508277132758516,-0.6269531074863786),0.006771008357265179),
 (7,(-0.5509252501932267,-0.5508277132758516,-0.6269531074863786),0.006771008357265179),
 (8,(-0.5509252501932267,-0.5508277132758516,-0.6269531074863786),0.006771008357265179),
]
print("l  N_side  conjectured 8*N_side  certified count  count/N_side")
for l,w,t in cases:
    ns=2**l; c,raw=certified(ns,w,t,max(200000,4000*ns))
    print(l,ns,8*ns,c,round(c/ns,4),"FALSE" if c>8*ns else "")
