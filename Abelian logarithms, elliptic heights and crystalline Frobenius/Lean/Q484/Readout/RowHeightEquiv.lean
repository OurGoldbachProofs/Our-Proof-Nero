import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (x : FullGrid (Fin n) N) (ψ : L →+* ℂ)

def rowHeight : ℝ :=
  if h : chartKeep C Q label x then
    max 2 ‖fun p : Option (Fin n) × ρ =>
      ψ (sectionValue C.U (C.coord p.2) (gridBlock Q label x p.1).toMul.left (h p.1))‖
  else 2

theorem two_le_rowHeight : 2 ≤ rowHeight C Q label x ψ := by
  unfold rowHeight
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem rowHeight_bound (h : chartKeep C Q label x) (j : Option (Fin n)) (u : ρ) :
    ‖ψ (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j))‖ ≤
      rowHeight C Q label x ψ := by
  rw [rowHeight, dif_pos h]
  exact le_trans (norm_le_pi_norm (fun p : Option (Fin n) × ρ =>
    ψ (sectionValue C.U (C.coord p.2) (gridBlock Q label x p.1).toMul.left (h p.1))) (j,u))
    (le_max_right _ _)

theorem rowHeight_le {B : ℝ} (hB : 2 ≤ B)
    (hb : ∀ (h : chartKeep C Q label x) (j : Option (Fin n)) (u : ρ),
      ‖ψ (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (h j))‖ ≤ B) :
    rowHeight C Q label x ψ ≤ B := by
  unfold rowHeight
  split
  · rename_i h
    exact max_le hB ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B)).mpr
      (fun p => hb h p.1 p.2))
  · exact hB

theorem rowHeight_galois
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (g : L ≃ₐ[K] L) :
    rowHeight C Q label x (ψ.comp g.toRingEquiv.toRingHom) =
      rowHeight C Q label (fullGridPerm label hi ho Q hf g x) ψ := by
  have hk := chartKeep_fullGridPerm C Q label hi ho hf g x
  by_cases h : chartKeep C Q label x
  · rw [rowHeight, dif_pos h, rowHeight, dif_pos (hk.mpr h)]
    apply congrArg (max (2 : ℝ))
    apply congrArg (fun f : Option (Fin n) × ρ → ℂ => ‖f‖)
    funext p
    have he (v w : fieldRows E.total L) (hw : g • v = w)
        (hv : v.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
        (hw' : w.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
        g (sectionValue C.U (C.coord p.2) v.toMul.left hv) =
          sectionValue C.U (C.coord p.2) w.toMul.left hw' := by
      subst w
      exact (sectionValue_embedding g.toRingEquiv.toRingHom C.U (C.coord p.2)
        v.toMul.left hv).symm
    exact congrArg ψ (he _ _ (gridBlock_smul Q label hi ho hf g x p.1) (h p.1) (hk.mpr h p.1))
  · rw [rowHeight, dif_neg h, rowHeight, dif_neg (mt hk.mp h)]

end
end Q484.Readout

