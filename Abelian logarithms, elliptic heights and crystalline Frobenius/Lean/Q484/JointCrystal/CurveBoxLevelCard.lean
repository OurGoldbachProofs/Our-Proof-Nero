import Q484.Height.ComplexTorsion

namespace Q484.JointCrystal
open Q484.Height

theorem curveBoxLevelCard {K : Type*} [NormedField K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) (N : ℕ) (hp : ¬ p ∣ N)
    (β : killedBy N W.Point ≃+ ZMod N × ZMod N)
    (β₂ : killedBy (2*N) W.Point ≃+ ZMod (2*N) × ZMod (2*N)) :
    ‖(N : K)‖ = 1 ∧ Nat.card {P : W.Point // N • P = 0} = N^2 ∧
      Nat.card {P : W.Point // (2*N) • P = 0} = (2*N)^2 := by
  have hn : N ≠ 0 := fun h => hp (h.symm ▸ dvd_zero p)
  refine ⟨?_,complexTorsion_card_of_basis N β hn,
    complexTorsion_card_of_basis (2*N) β₂ (mul_ne_zero (by decide) hn)⟩
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)

end Q484.JointCrystal
