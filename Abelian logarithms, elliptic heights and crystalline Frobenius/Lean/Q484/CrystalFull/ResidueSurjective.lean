import Q484.CrystalFull.ResidueDenominator

namespace Q484.CrystalFull
open IsLocalRing
attribute [local instance] Ideal.Quotient.field

variable {K : Type*} [Field K] [CharZero K] (V : ValuationSubring K)

noncomputable def integral_reduction : integralClosure ℤ K →+* ResidueField V :=
  (residue V).comp (integral_in_valuation V)

theorem integral_reduction_ker : RingHom.ker (integral_reduction V) = valuation_center V := by
  ext x
  rw [RingHom.mem_ker]
  exact residue_eq_zero_iff _

theorem center_below_maximal (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p] :
    ((valuation_center V).under ℤ).IsMaximal := by
  apply Ideal.IsPrime.isMaximal inferInstance
  intro e
  have h : (p : ℤ) ∈ (valuation_center V).under ℤ := by
    change algebraMap ℤ (integralClosure ℤ K) (p : ℤ) ∈ valuation_center V
    rw [← integral_reduction_ker,RingHom.mem_ker,map_natCast,map_natCast,CharP.cast_eq_zero _ p]
  rw [e,Ideal.mem_bot] at h
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h)

theorem valuation_center_maximal (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p] :
    (valuation_center V).IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (valuation_center V) (center_below_maximal V p)

theorem integral_reduction_surjective [Algebra.IsAlgebraic ℚ K] (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField V) p] :
    Function.Surjective (integral_reduction V) := by
  classical
  let f := integral_reduction V
  haveI : (RingHom.ker f).IsMaximal := by
    rw [show RingHom.ker f = valuation_center V from integral_reduction_ker V]
    exact valuation_center_maximal V p
  let F := Ideal.Quotient.lift (RingHom.ker f) f (fun _ h => h)
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  by_cases h : x.val = 0
  · have hx : x = 0 := Subtype.ext h
    exact ⟨0,by rw [hx,map_zero,map_zero]⟩
  obtain ⟨y,hy,hyx⟩ := valuation_denominator V x.val x.property h
  let a : integralClosure ℤ K := ⟨x.val * y.val,hyx⟩
  have hfy : f y ≠ 0 := fun e => hy (by rw [← integral_reduction_ker]; exact e)
  have hfa : f a = residue V x * f y := by
    have he : integral_in_valuation V a = x * integral_in_valuation V y := Subtype.ext rfl
    change residue V (integral_in_valuation V a) = residue V x * residue V (integral_in_valuation V y)
    rw [he,map_mul]
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (RingHom.ker f) a / Ideal.Quotient.mk (RingHom.ker f) y)
  refine ⟨b,?_⟩
  change F (Ideal.Quotient.mk (RingHom.ker f) b) = residue V x
  rw [hb,map_div₀]
  change f a / f y = _
  rw [hfa,mul_div_cancel_right₀ _ hfy]

end Q484.CrystalFull
