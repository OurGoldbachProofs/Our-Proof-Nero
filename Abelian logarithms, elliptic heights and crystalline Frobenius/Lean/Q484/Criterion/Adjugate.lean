import Mathlib

/-! The evaluated tensor in (polyH), Q484_Heights_Frobenius.tex 1278–1291.
At a complex sample all coefficient embeddings have already been applied.
The degree law and the action on pure powers are the two tensor interfaces. -/

namespace Q484.Criterion

variable {ι F V : Type*} [Fintype ι] [DecidableEq ι] [Field F]
  [AddCommGroup V] [Module F V]

noncomputable def polyH (k : ℕ) (purePower : (ι → F) → V)
    (K K₀ : Matrix ι ι F) (e : ι → F) (f f₀ : F) : V :=
  K.det ^ k • purePower e -
    (f / f₀) • purePower (K.adjugate.mulVec (K₀.mulVec e))

theorem polyH_true (k : ℕ) (purePower : (ι → F) → V)
    (K K₀ : Matrix ι ι F) (e : ι → F) (f f₀ : F)
    (hdet : K.det = 1) (hf : f = 0) :
    polyH k purePower K K₀ e f f₀ = purePower e := by
  simp [polyH, hdet, hf]

theorem adjugate_orbit (D K : Matrix ι ι F) (x : ι → F) :
    D.mulVec (K.mulVec (K.adjugate.mulVec x)) = K.det • D.mulVec x := by
  have h : K.mulVec (K.adjugate.mulVec x) = K.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul]

theorem polyH_transformed (k : ℕ) (purePower : (ι → F) → V)
    (D K K₀ : Matrix ι ι F) (e : ι → F) (f f₀ : F)
    (L : V →ₗ[F] V)
    (hdegree : ∀ (c : F) (x : ι → F), purePower (c • x) = c ^ k • purePower x)
    (haction : ∀ x, L (purePower x) = purePower (D.mulVec (K.mulVec x))) :
    L (polyH k purePower K K₀ e f f₀) =
      K.det ^ k • (purePower (D.mulVec (K.mulVec e)) -
        (f / f₀) • purePower (D.mulVec (K₀.mulVec e))) := by
  unfold polyH
  rw [map_sub, map_smul, map_smul, haction, haction, adjugate_orbit,
    hdegree, smul_sub, smul_comm (f / f₀) (K.det ^ k)]

end Q484.Criterion
