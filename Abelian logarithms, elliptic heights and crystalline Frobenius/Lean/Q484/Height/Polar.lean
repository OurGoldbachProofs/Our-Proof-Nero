import Q484.Height.Bernardi
import Q484.Height.Fine

namespace Q484.Height

/-- Section 6, lines 2354–2364. The actual polarized family on a list of
points, using the logarithmic formula for the marked extension. -/
theorem bernardi_joint {G K L ι : Type*} [AddCommGroup G]
    [Field K] [Field L] [CharZero L] [Algebra K L]
    (log : L → L) (mulLog : ∀ x y, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y)
    (d σ H q : G → L) (P : ι → G) (t : ι → L) (g : Sym2 ι → L)
    (i j : Sym2 ι → ι) (b : K)
    (hd : ∀ k, d (P k) ≠ 0) (hs : ∀ k, σ (P k) ≠ 0)
    (hdp : ∀ z, d (P (i z) + P (j z)) ≠ 0) (hsp : ∀ z, σ (P (i z) + P (j z)) ≠ 0)
    (hq : ∀ x y, q (x+y) = q x + q y)
    (hh : ∀ x, σ x ≠ 0 → H x =
      2*(log (d x / σ x) - algebraMap K L b * q x^2 / 24))
    (hg : ∀ z, g z =
      log (d (P (i z) + P (j z)) * σ (P (i z)) * σ (P (j z)) /
        (d (P (i z)) * d (P (j z)) * σ (P (i z) + P (j z)))) +
        t (i z) * q (P (j z)))
    (marked : AlgebraicIndependent K (Sum.elim (Sum.elim (q ∘ P) t) g)) :
    AlgebraicIndependent K (Sum.elim (q ∘ P)
      (fun z => heightPolar H (P (i z)) (P (j z)))) := by
  refine fine_joint _ t g _ i j (b/12) ?_ marked
  intro z
  rw [map_div₀, map_ofNat]
  exact bernardi_pairing log mulLog d σ H q _ _ _ _ _
    (hd _) (hd _) (hdp z) (hs _) (hs _) (hsp z) (hq _ _) hh (hg z)

end Q484.Height
