import LT.Gek7
import LT.Two11

/-! Headline theorems for Akbary–Parks Conjecture 1.9 (local factors of the
Lang–Trotter constant for two elliptic curves).

* `LT.Ssum p K t1 t2` = Σ over units u mod p^K of m(t₁,u) m(t₂,u), where
  `LT.mcnt N t u` counts 2×2 matrices over ℤ/N with trace t and determinant u
  (the paper's eq. (4)).
* `LT.alpha p t1 t2` = max(ν_p(t₁+t₂), ν_p(t₁−t₂)).
-/

#check @LT.akbary_parks_odd_complete
#check @LT.akbary_parks_two
#check @LT.gekeler_all

#print axioms LT.akbary_parks_odd_complete
#print axioms LT.akbary_parks_two
