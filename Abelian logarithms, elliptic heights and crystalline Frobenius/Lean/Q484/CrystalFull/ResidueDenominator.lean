import Q484.CrystalFull.ResidueCut

namespace Q484.CrystalFull
open Polynomial IsLocalRing

variable {K : Type*} [Field K] [CharZero K]

noncomputable def integral_in_valuation (V : ValuationSubring K) :
    integralClosure ℤ K →+* V :=
  (integralClosure ℤ K).val.toRingHom.codRestrict V.toSubring fun x =>
    Subring.isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn V K)
      (show IsIntegral ℤ x.val from x.property).tower_top

noncomputable def valuation_center (V : ValuationSubring K) : Ideal (integralClosure ℤ K) :=
  Ideal.comap (integral_in_valuation V) (maximalIdeal V)

instance valuation_center_prime (V : ValuationSubring K) : (valuation_center V).IsPrime := by
  unfold valuation_center
  infer_instance

theorem center_nonunits (V : ValuationSubring K) (a : integralClosure ℤ K) :
    a ∈ valuation_center V ↔ a.val ∈ V.nonunits :=
  (ValuationSubring.coe_mem_nonunits_iff (a := integral_in_valuation V a)).symm

theorem center_below (V W : ValuationSubring K) (p : ℕ)
    [CharP (ResidueField V) p] [CharP (ResidueField W) p] :
    (valuation_center V).under ℤ = (valuation_center W).under ℤ := by
  ext n
  change integral_in_valuation V (algebraMap ℤ (integralClosure ℤ K) n) ∈ maximalIdeal V ↔
    integral_in_valuation W (algebraMap ℤ (integralClosure ℤ K) n) ∈ maximalIdeal W
  rw [← residue_eq_zero_iff,← residue_eq_zero_iff]
  rw [show algebraMap ℤ (integralClosure ℤ K) n = (n : integralClosure ℤ K) from rfl]
  simp only [map_intCast,CharP.intCast_eq_zero_iff (ResidueField V) p,
    CharP.intCast_eq_zero_iff (ResidueField W) p]

set_option maxHeartbeats 600000 in
theorem valuation_denominator [Algebra.IsAlgebraic ℚ K] (V : ValuationSubring K)
    (x : K) (hx : x ∈ V) (hn : x ≠ 0) :
    ∃ y : integralClosure ℤ K, y ∉ valuation_center V ∧ x*y.val ∈ integralClosure ℤ K := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have alg : IsAlgebraic ℤ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ
  obtain ⟨f,hf,he⟩ := alg
  obtain ⟨m,hm,hunit,hmax⟩ := primitive_residue_index V f.primPart f.isPrimitive_primPart
  obtain ⟨hi,hix⟩ := integral_cut f.primPart x hn (aeval_primPart_eq_zero hf he) m
  let S := f.primPart.support.filter (m ≤ ·)
  let t : V := ⟨x,hx⟩
  let y : V := ∑ i ∈ S, (f.primPart.coeff i : V) * t ^ (i-m)
  have hy : y.val = ∑ i ∈ S, (f.primPart.coeff i : K) * x ^ (i-m) := by
    change V.toSubring.subtype y = _
    simp only [y,map_sum,map_mul,map_pow,map_intCast]
    rfl
  have hres : residue V y = (f.primPart.coeff m : ResidueField V) := by
    unfold y
    rw [map_sum,Finset.sum_eq_single m]
    · simp
    · intro i hi' him
      obtain ⟨hfi,hmi⟩ := Finset.mem_filter.mp hi'
      rw [map_mul,map_intCast,hmax i hfi (lt_of_le_of_ne hmi (Ne.symm him)),zero_mul]
    · exact fun h => (h (Finset.mem_filter.mpr ⟨hm,le_rfl⟩)).elim
  refine ⟨⟨y.val,by rw [hy]; exact hi⟩,?_,?_⟩
  · rw [center_nonunits]
    change y.val ∉ V.nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff,← residue_eq_zero_iff,hres]
    exact hunit
  · change x*y.val ∈ integralClosure ℤ K
    rw [hy]
    exact hix

end Q484.CrystalFull



