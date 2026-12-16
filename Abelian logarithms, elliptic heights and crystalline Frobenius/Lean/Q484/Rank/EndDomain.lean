import Q484.Rank.EndRing

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- A homomorphism from a divisible group into a finite kernel vanishes. -/
theorem zero_of_finite_kernel_composite {P : Type*} [AddCommGroup P]
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : P => n • x))
    (s t : P →+ P) (hf : Finite s.ker) (h : ∀ x, s (t x) = 0) : t = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hsurj (Nat.card s.ker) Nat.card_pos x
  let z : s.ker := ⟨t y, h y⟩
  have hz : Nat.card s.ker • z = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z)
  have hk := congrArg s.ker.subtype hz
  rw [map_nsmul, map_zero] at hk
  change t (Nat.card s.ker • y) = 0
  rw [map_nsmul]
  exact hk

/-- §11. Nonzero rational endomorphisms of a simple abelian variety
have finite kernel. Positive multiplication on geometric points is onto. -/
theorem endRing_zero_of_mul_eq_zero (A : AbelianVariety ℚ) (K : Type)
    [Field K] [Algebra ℚ K]
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : A.pointsOver K => n • x))
    (hfin : ∀ s : endRing A K, s ≠ 0 → Finite (s.val : A.pointsOver K →+ A.pointsOver K).ker)
    (s t : endRing A K) (hs : s ≠ 0) (h : s * t = 0) : t = 0 := by
  apply Subtype.ext
  apply zero_of_finite_kernel_composite hsurj s.val t.val (hfin s hs)
  intro x
  exact congrArg (fun r : endRing A K => r.val x) h

end Q484.Rank
