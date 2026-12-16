import Q484.Readout.RowHeightEquiv
import Q484.Division.ReceivingGrid

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Division
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)

theorem zeroArchHeight (x : FullGrid (Fin n) N) (ψ : F →+* ℂ) :
    rowHeight C 0 label x ψ = rowHeight C Q label (0,x.2) ψ := by
  have he : gridBlock 0 label x = gridBlock Q label (0,x.2) := by
    funext j
    cases j <;> simp [gridBlock]
  have hk : chartKeep C 0 label x ↔ chartKeep C Q label (0,x.2) := by
    simp only [chartKeep, he]
  by_cases hx : chartKeep C 0 label x
  · rw [rowHeight, dif_pos hx, rowHeight, dif_pos (hk.mp hx)]
    simp only [he]
  · rw [rowHeight, dif_neg hx, rowHeight, dif_neg (mt hk.mpr hx)]

theorem zeroArch [NumberField F] {q height : ℕ}
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (hw : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (hheight : ∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) :
    ∃ good' : InfinitePlace F → FullGrid (Fin n) N → Prop,
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ good' w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      ∀ w x, good' w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height := by
  refine ⟨fun w x => arch w (0,x.2), ?_, ?_⟩
  · intro w x
    have he (a : Option (Fin n) → Fin n → ZMod N) :
        (0,x.2) + gridTorsionEmbed (Fin n) N a =
          (0,(x + gridTorsionEmbed (Fin n) N a).2) := by
      apply Prod.ext
      · change (0 : Fin N) + 0 = 0
        exact zero_add _
      · rfl
    simpa only [he] using hw w (0,x.2)
  · intro w x hx
    rw [zeroArchHeight C Q label]
    exact hheight w _ hx

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroArch
