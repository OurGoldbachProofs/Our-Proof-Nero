import Q484.Curve.SigmaBlocks
import Q484.Rank.TensorLog

namespace Q484.Curve
open Q484.Rank
open scoped TensorProduct

theorem sigmaRationalSpan {A V L : Type*} [AddCommGroup A] [Field L] [CharZero L]
    [AddCommGroup V] [Module L V] [Module ℚ V] [IsScalarTower ℚ L V]
    (Γ : AddSubgroup A) (log : A →+ V) (x : ℚ ⊗[ℤ] A) :
    x ∈ Submodule.span ℚ (rationalTensor A '' logPreimage Γ log L) ↔
      rationalLift log x ∈ Submodule.span L (log '' (Γ : Set A)) := by
  let S := Submodule.span L (log '' (Γ : Set A))
  obtain ⟨t,ht,y,hy⟩ := rationalTensor_denominator x
  have h : log y = (t : L) • rationalLift log x := by
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, hy, rationalLift_apply]
  constructor
  · intro hx
    have hsub : ∀ z ∈ Submodule.span ℚ (rationalTensor A '' logPreimage Γ log L),
        rationalLift log z ∈ S := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b,hb,rfl⟩ := hz
        rw [rationalLift_apply]
        exact hb
      | zero => rw [map_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul c z _ hz =>
        rw [map_smul]
        exact (S.restrictScalars ℚ).smul_mem c hz
    exact hsub x hx
  · intro hx
    have hy' : y ∈ logPreimage Γ log L := by
      change log y ∈ S
      rw [h]
      exact S.smul_mem _ hx
    have hm := Submodule.subset_span (R := ℚ)
      (show rationalTensor A y ∈ rationalTensor A '' logPreimage Γ log L from ⟨y,hy',rfl⟩)
    rw [← hy, ← Int.cast_smul_eq_zsmul ℚ] at hm
    have hn := (Submodule.span ℚ (rationalTensor A '' logPreimage Γ log L)).smul_mem (t : ℚ)⁻¹ hm
    rwa [inv_smul_smul₀ (Int.cast_ne_zero.mpr ht : (t : ℚ) ≠ 0)] at hn

end Q484.Curve

