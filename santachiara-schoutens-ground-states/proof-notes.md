# Step 5 cases (all six charge triples, q1+q2+q3 = -1, s_i ≡ q_i mod 2)

Identity: (-1)^{s1} Φ[(a1+a2, q1+q2+1)|(a3,q3)] + (-1)^{s1+s2} Φ[(a1,q1)|(a2+a3, q2+q3+1)] - Φ[(a3+a1, q3+q1+1)|(a2,q2)] = 0,
with Φ[(A,0)|(A',0)] = A-A', Φ[(A,1)|(A',-1)] = 2A', Φ[(A,-1)|(A',1)] = -2A.

1. (-1,0,0): signs -,-.  -(a1+a2-a3) - (-2a1) - (a3+a1-a2) = 0.
2. (0,-1,0): signs +,-.  (a1+a2-a3) - (a1-a2-a3) - 2a2 = 0.
3. (0,0,-1): signs +,+.  2a3 + (a1-a2-a3) - (a3+a1-a2) = 0.
4. (-1,-1,1): signs -,+. -(-2(a1+a2)) + (-2a1) - 2a2 = 0.
5. (-1,1,-1): signs -,+. -(2a3) + (-2a1) - (-2(a3+a1)) = 0.
6. (1,-1,-1): signs -,+. -(2a3) + 2(a2+a3) - 2a2 = 0.

Sign of the wrap term: inserting at site L-1 merges C3 (ends at L-2) and C1 (starts at 0). With clusters ordered by start,
[c,C1,C2,C3] -> [C3,c,C1,C2] costs (-1)^{s3(1+s1+s2)}; putting the merged cluster E after C2 costs (-1)^{s2(s1+s3+1)};
rotating by T^{a3} to a based state costs (-1)^{a3} (eigenvalue) times (-1)^{s2(s1+s3+1)} (reordering). Total (-1)^{s3(s1+s2)+s3+1+... } = (-1)^{s3(s1+s2+1)+1} = -1 since s1+s2+s3 is odd.
