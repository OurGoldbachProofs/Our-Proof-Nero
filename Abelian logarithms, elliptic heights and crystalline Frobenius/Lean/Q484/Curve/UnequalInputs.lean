import Q484.Geometry.Milne
import Q484.Curve.UnequalGeometric

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem geometric_block_inputs (A : AbelianVariety ℚ)
    {B D : Type*} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    [DivisionRing D] [Algebra ℚ D]
    (G : Subgroup (B ≃ₐ[ℚ] B)) (ground : D →ₐ[ℚ] B)
    (e : TensorProduct ℤ ℚ ↥(geometricEndomorphisms A Ω) ≃ₗ[ℚ] B)
    (milne : A.MilneFiniteFlat)
    (base : ∀ s : endRing A Ω, ∃ d : D,
      e (rationalTensor _ ⟨s.val,rational_is_geometric A Ω s⟩) = ground d)
    (φ : (Ω ≃ₐ[ℚ] Ω) → G) (onto : Function.Surjective φ)
    (action : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ s : ↥(geometricEndomorphisms A Ω),
      e (rationalTensor _ ⟨conjugateAdd σ s.val,geometric_end_stable A Ω σ s.val s.property⟩) =
        (φ σ).val (e (rationalTensor _ s))) :
    Finite G ∧ (∀ z : B, (∀ τ : G, τ.val z = z) → z ≠ 0 → IsUnit z) := by
  constructor
  · apply finite_geometric_block_action A G e
    intro τ
    obtain ⟨σ,rfl⟩ := onto τ
    exact ⟨σ,fun s => (action σ s).symm⟩
  let inc := e.toLinearMap.toAddMonoidHom.comp (rationalTensor (geometricEndomorphisms A Ω))
  refine fixed_geometric_unit A G ground inc ?_ ?_ base (fun σ => ⟨φ σ,action σ⟩)
  · apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    have hz := e.injective (show e (rationalTensor _ s) = e 0 from hs.trans (map_zero e).symm)
    obtain ⟨n,hn,h⟩ := (rationalTensor_eq_zero_iff s).mp hz
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,hy⟩ := A.milne_surjective_over Ω milne n.natAbs (Int.natAbs_pos.mpr hn) x
    have hval : (n • s.val : AddMonoid.End (A.pointsOver Ω)) = 0 := congrArg Subtype.val h
    have hv : n • s.val y = 0 := by
      simpa using DFunLike.congr_fun hval y
    change s.val x = 0
    change n.natAbs • y = x at hy
    rw [← hy,map_nsmul]
    cases n with
    | ofNat k => simpa using hv
    | negSucc k =>
      change -(↑(k+1 : ℕ) : ℤ) • s.val y = 0 at hv
      rw [neg_smul,neg_eq_zero,natCast_zsmul] at hv
      exact hv
  · intro z
    obtain ⟨n,hn,s,hs⟩ := rationalTensor_denominator (e.symm z)
    have h : inc s = n • z := by
      change e (rationalTensor _ s) = _
      rw [← hs,map_zsmul,e.apply_symm_apply]
    cases n with
    | ofNat k =>
      refine ⟨k, Nat.pos_of_ne_zero ?_,s,by simpa using h⟩
      rintro rfl
      exact hn rfl
    | negSucc k =>
      refine ⟨k+1,Nat.succ_pos k,-s,?_⟩
      change inc s = -(↑(k+1 : ℕ) : ℤ) • z at h
      rw [map_neg,h,neg_smul,neg_neg,natCast_zsmul]

end Q484.Curve
