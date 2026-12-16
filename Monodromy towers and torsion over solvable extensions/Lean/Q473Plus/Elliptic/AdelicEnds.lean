import Q473Plus.Elliptic.FiniteCommuting
import Q473Plus.Elliptic.TateScalar
import Q473Plus.Transvection

namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Matrix
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {N : Type} [Fintype N] [DecidableEq N]

noncomputable def linearTate (A : AbelianVariety K) (C : LayerCoordinates p N A.Points) :
    Gal K →* ((N → ℤ_[p]) ≃ₗ[ℤ_[p]] (N → ℤ_[p])) := by
  let R := LayerCoordinates.representation (Gal K) C
  exact {
    toFun := fun σ => {
      toLinearMap := Matrix.toLin' (R σ).val
      invFun := (R σ⁻¹).val.mulVec
      left_inv := fun x => by
        change (R σ⁻¹).val.mulVec ((R σ).val.mulVec x) = _
        rw [mulVec_mulVec,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,one_mulVec]
      right_inv := fun x => by
        change (R σ).val.mulVec ((R σ⁻¹).val.mulVec x) = _
        rw [mulVec_mulVec,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,one_mulVec] }
    map_one' := by
      apply LinearEquiv.ext
      intro x
      change (R 1).val.mulVec x = x
      rw [map_one,Units.val_one,one_mulVec]
    map_mul' := by
      intro σ τ
      apply LinearEquiv.ext
      intro x
      change (R (σ*τ)).val.mulVec x = (R σ).val.mulVec ((R τ).val.mulVec x)
      rw [map_mul,Units.val_mul,mulVec_mulVec] }

theorem integer_ends_of_full (analytic : GeometricUniformisation)
    (A : AbelianVariety K) (hd : 0 < A.dim) (C : LayerCoordinates p N A.Points)
    (B : (N → ℤ_[p]) →ₗ[ℤ_[p]] (N → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p])
    (alt : ∀ x, B x x = 0) (w v : N → ℤ_[p]) (hw : B w v = 1)
    {F : ℕ → Type*} [∀ i, Group (F i)] (ρ : Gal K →* ∀ i, F i)
    (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup N ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (full : ∀ e : (N → ℤ_[p]) ≃ₗ[ℤ_[p]] (N → ℤ_[p]),
      (∀ x y, B (e x) (e y) = B x y) → ∃ g, ∀ x, (j g).val.mulVec x = e x) :
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) := by
  classical
  apply integer_iso analytic A hd
  intro r
  obtain ⟨H,fin,comm⟩ := finite_commuting analytic A
  have lift (e : (N → ℤ_[p]) ≃ₗ[ℤ_[p]] (N → ℤ_[p]))
      (he : ∀ x y, B (e x) (e y) = B x y) : ∃ σ, linearTate A C σ = e := by
    obtain ⟨g,hg⟩ := full e he
    obtain ⟨σ,hσ⟩ := sur (Function.update (1 : ∀ i, F i) p g)
    refine ⟨σ,LinearEquiv.ext fun x => ?_⟩
    change (LayerCoordinates.representation (Gal K) C σ).val.mulVec x = _
    rw [← compat]
    change (j (ρ σ p)).val.mulVec x = _
    rw [hσ,Function.update_self,hg]
  have hc (σ : Gal K) (hσ : σ ∈ H) (x : N → ℤ_[p]) :
      integralMap C C r.val (linearTate A C σ x) = linearTate A C σ (integralMap C C r.val x) := by
    have h := congrArg (fun M : Matrix N N ℤ_[p] => M.mulVec x)
      (matrix_natural C C r.val σ (comm σ hσ r))
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    unfold tateMatrix at h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact h
  obtain ⟨a,ha⟩ := centralizer_full B alt w v hw (integralMap C C r.val)
    (linearTate A C) lift H fin hc
  exact integral_of_tate_scalar analytic A hd C r a ha

end Q473Plus.Elliptic
