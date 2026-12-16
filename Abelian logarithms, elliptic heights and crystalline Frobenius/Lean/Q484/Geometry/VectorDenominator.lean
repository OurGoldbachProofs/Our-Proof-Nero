import Mathlib

namespace Q484.Geometry
open CategoryTheory AlgebraicGeometry

theorem vectorDenominator {X : Scheme} [IsAffine X] {ι : Type*} [Finite ι]
    (h : Γ(X, ⊤)) (t : ι → Γ(X.basicOpen h, ⊤)) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ a : ι → Γ(X, ⊤), ∀ i,
      (X.basicOpen h).ι.appTop (a i) = ((X.basicOpen h).ι.appTop h) ^ m * t i := by
  classical
  choose d b hb using fun i => IsLocalization.Away.surj h (t i)
  obtain ⟨n, hn⟩ := (Set.finite_range d).bddAbove
  refine ⟨n, fun m hm => ⟨fun i => h ^ (m - d i) * b i, fun i => ?_⟩⟩
  have hi : d i ≤ m := (hn (Set.mem_range_self i)).trans hm
  have he : (X.basicOpen h).ι.appTop (b i) =
      ((X.basicOpen h).ι.appTop h) ^ d i * t i :=
    (hb i).symm.trans (mul_comm _ _)
  rw [map_mul, map_pow, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

end Q484.Geometry
