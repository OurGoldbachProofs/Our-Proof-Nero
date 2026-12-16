import Mathlib

namespace Q473Plus.Lie.Grid
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

abbrev integralAlg : Algebra ℤ_[p] (PadicAlgCl p) := inferInstance

theorem integral_faithful : FaithfulSMul ℤ_[p] (PadicAlgCl p) := by
  apply (faithfulSMul_iff_algebraMap_injective ℤ_[p] (PadicAlgCl p)).mpr
  exact (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])

def completeEmbedding : integralClosure ℤ_[p] (PadicAlgCl p) →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp
    (integralClosure ℤ_[p] (PadicAlgCl p)).val.toRingHom

theorem completeEmbedding_ball (z : integralClosure ℤ_[p] (PadicAlgCl p)) :
    ‖completeEmbedding p z‖ ≤ 1 := by
  let V := (PadicAlgCl.valued p).v.valuationSubring
  have base (x : ℤ_[p]) : algebraMap ℤ_[p] (PadicAlgCl p) x ∈ V := by
    change ‖((x : ℚ_[p]) : PadicAlgCl p)‖₊ ≤ 1
    change ‖((x : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1
    rw [PadicAlgCl.norm_extends]
    exact x.2
  letI : Algebra ℤ_[p] V :=
    ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict V base).toAlgebra
  letI : IsScalarTower ℤ_[p] V (PadicAlgCl p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  have hz : IsIntegral ℤ_[p] (z : PadicAlgCl p) := z.2
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral V (z : PadicAlgCl p) from hz.tower_top)
  change ‖((z : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
  rw [PadicComplex.norm_extends, ← hv]
  exact (show ‖(v : PadicAlgCl p)‖₊ ≤ 1 from v.2)

theorem completeEmbedding_prime : (p : ℂ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem completeEmbedding_small : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← PadicComplex.coe_natCast p p, PadicComplex.norm_extends,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
  have h : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simpa [one_div] using inv_lt_one_of_one_lt₀ h

end
end Q473Plus.Lie.Grid
