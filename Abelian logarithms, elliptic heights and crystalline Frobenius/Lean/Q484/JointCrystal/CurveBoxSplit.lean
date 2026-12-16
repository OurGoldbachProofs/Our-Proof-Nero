import Q484.Criterion.ColumnSplit
import Q484.Criterion.ColumnRange
import Q484.General.DenseSelection

namespace Q484.JointCrystal
open Q484.Main (integralSolutions)
open Q484.General Q484.Criterion Q484.Scales Q484.Stopping Module
open scoped Classical

theorem curveBoxSplit {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {G : Set (κ → ℤ)} {k p b d n j q : ℕ} {pool : Finset ℕ}
    (hs : DenseSelectedAt e x G k p b d n j q pool) :
    let F := stageSystem x G d (level b d) (cutoff b) n j
    ∃ (w : ℕ) (A : Matrix κ (Fin w) ℤ) (D : Matrix (Fin w) κ ℤ),
      0 < w ∧ w ≤ d ∧ D * A = 1 ∧
      (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b n j) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      ∀ N : ℕ, Function.LeftInverse (ColumnMap N D) (ColumnMap N A) ∧
        (ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) := by
  intro F
  have h : 0 < finrank ℤ (integralSolutions F) ∧ finrank ℤ (integralSolutions F) ≤ d ∧
      ∃ w : ℕ, ∃ B : Module.Basis (Fin w) ℤ (integralSolutions F),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b n j) ∧
        equationSpace ℚ F = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ)) := hs.basis
  rw [← rationalLattice_equations F] at h ⊢
  obtain ⟨hw,hd,w,B,hB,hspan⟩ := h
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin] at hw hd
  obtain ⟨A,D,he,hD,hA⟩ := columnSplit _ B
  refine ⟨w,A,D,hw,hd,hD,?_,?_,fun N => ⟨columnMap_split N A D hD,
    columnMap_range N A _ hA⟩⟩
  · intro i y
    rw [he]
    exact hB i y
  · simp only [he]
    exact hspan

end Q484.JointCrystal
