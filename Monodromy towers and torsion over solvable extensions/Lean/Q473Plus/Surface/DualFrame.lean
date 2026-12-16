import Q473Plus.Surface.RationalFrame
import Q473Plus.Surface.ActualLog

namespace Q473Plus.Surface
open Matrix Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime]

noncomputable def inverseTranspose (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) :
    H →* Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] where
  toFun i := ⟨(i.val⁻¹).valᵀ,i.val.valᵀ,by
    rw [← transpose_mul,Units.mul_inv,transpose_one],by
    rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  map_one' := by
    apply Units.ext
    change ((1 : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])⁻¹).valᵀ = 1
    simp
  map_mul' i j := by
    apply Units.ext
    change ((i.val * j.val)⁻¹).valᵀ = (i.val⁻¹).valᵀ * (j.val⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Units.val_mul,transpose_mul]

noncomputable def dualFrame (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (F : (SurfaceEnd p)ˣ) : H →* (SurfaceEnd p)ˣ :=
  (MulAut.conj F).toMonoidHom.comp
    ((Units.map (rationalRing p).toMonoidHom).comp (inverseTranspose H))

theorem dualFrame_action (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    {D t v w : ℤ_[p]} (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p (E X).val)
    (h : ℕ) (i : Subgroup.derivedSeries H h) (X : Fin 4 → ℤ_[p]) :
    (dualFrame H F (i.val⁻¹)).val (rationalVector p (E X).val) =
      rationalVector p (E (integralTranspose H h i X)).val := by
  have eq : (F⁻¹).val (F.val (rationalVector p X)) = rationalVector p X := by
    change ((F⁻¹).val * F.val) (rationalVector p X) = _
    rw [Units.inv_mul]
    rfl
  rw [← hF,← hF]
  change F.val (rationalOperator p ((i.val.val⁻¹)⁻¹).valᵀ
    ((F⁻¹).val (F.val (rationalVector p X)))) = _
  rw [inv_inv,eq,rationalOperator_apply]
  rfl

end Q473Plus.Surface

