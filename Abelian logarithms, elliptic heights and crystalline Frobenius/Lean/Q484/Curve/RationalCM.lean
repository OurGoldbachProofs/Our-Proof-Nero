import Q484.Curve.GaussianFive
import Q484.Rank.TensorLog
import Q484.Rank.SchemeChart

namespace Q484.Curve
open Q484.Geometry Q484.Rank
noncomputable section

private abbrev ACField := AlgebraicClosure ℚ

/-- Clearing a single denominator preserves faithfulness of an additive representation. -/
theorem rationalCM_injective {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module ℚ V] (r : G →+ V) (hr : Function.Injective r) :
    Function.Injective (rationalLift r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz := congrArg (rationalLift r) hy
  rw [map_zsmul, hx, smul_zero, rationalLift_apply] at hz
  have he : y = 0 := hr (hz.symm.trans (map_zero r).symm)
  rw [he, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast ha)

private theorem rationalCM_clear {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : ℤ) (ha : a ≠ 0) (x y : V) (h : a • x = y) : x = (a : ℚ)⁻¹ • y := by
  have hn : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  rw [← h, inv_smul_smul₀ hn]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Galois compatibility on the integral endomorphisms suffices for the
rationalized representation. No finite generation of the endomorphism ring is used. -/
theorem rationalCM (A : AbelianVariety ℚ)
    (r : endRing A ACField →+ (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive))
    (faithful : Function.Injective r) (unit : r 1 = (1,0))
    (gal : ∀ (e : endRing A ACField) (σ : ACField ≃ₐ[ℚ] ACField) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      (((r e).1 y).val (absoluteFive σ i) : ACField) +
        ((r e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((r e).1 x).val i : ACField) + ((r e).2 x).val i * algebraicI)) :
    ∃ R : rationalEnds A ACField →ₗ[ℚ]
      (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive),
      Function.Injective R ∧ R 1 = (1,0) ∧
      ∀ (e : rationalEnds A ACField) (σ : ACField ≃ₐ[ℚ] ACField) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      (((R e).1 y).val (absoluteFive σ i) : ACField) +
        ((R e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((R e).1 x).val i : ACField) + ((R e).2 x).val i * algebraicI) := by
  let R := rationalLift (G := ↥(endRing A ACField))
    (V := Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive) r
  have hi := rationalCM_injective (G := ↥(endRing A ACField))
    (V := Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive) r faithful
  have hu := (rationalLift_apply (G := ↥(endRing A ACField))
    (V := Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive) r 1).trans unit
  refine ⟨R, hi, hu, ?_⟩
  intro e σ x y he i
  obtain ⟨a,ha,b,hb⟩ := rationalTensor_denominator e
  obtain ⟨u,hf,hg⟩ := gaussianFive_scalar (r b).1 (r b).2 (gal b)
  have hs := congrArg R hb
  dsimp only [R] at hs
  rw [map_zsmul, rationalLift_apply] at hs
  have hk := rationalCM_clear a ha (R e) (r b) hs
  rw [hk]
  simp [hf, hg, he]

end
end Q484.Curve
