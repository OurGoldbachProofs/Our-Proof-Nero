import Q484.Criterion.ColumnSplit
import Q484.Criterion.ColumnRange
import Q484.Main.SelectedSequence

namespace Q484.Stopping
open Q484.Main Q484.Criterion Q484.Scales Q484.Readout Module
open scoped Classical

theorem selected_node_columns {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d n j q : ℕ} (hs : SelectedAt k τ U v p b d n j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) n j
    let κ := Fin k → Letter ι
    ∃ (w : ℕ) (A : Matrix κ (Fin w) ℤ) (D : Matrix (Fin w) κ ℤ),
      0 < w ∧ w ≤ d ∧ D * A = 1 ∧
      (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b n j) ∧
      (∀ i, A.col i ≠ 0) ∧
      Submodule.span ℤ (Set.range A.col) = integralSolutions F ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      ∀ N : ℕ, Function.LeftInverse (ColumnMap N D) (ColumnMap N A) ∧
        (ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) := by
  intro F κ
  have h : 0 < finrank ℤ (integralSolutions F) ∧ finrank ℤ (integralSolutions F) ≤ d ∧
      ∃ w : ℕ, ∃ B : Module.Basis (Fin w) ℤ (integralSolutions F),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b n j) ∧
        equationSpace ℚ F = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ)) := hs.basis
  rw [← rationalLattice_equations F] at h ⊢
  obtain ⟨hw,hd,w,B,hB,hspan⟩ := h
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin] at hw hd
  obtain ⟨A,D,he,hD,hA⟩ := columnSplit _ B
  refine ⟨w,A,D,hw,hd,hD,?_,?_,hA,?_,fun N => ⟨columnMap_split N A D hD,
    columnMap_range N A _ hA⟩⟩
  · intro i y
    rw [he]
    exact hB i y
  · intro i hi
    apply B.ne_zero i
    apply Subtype.ext
    funext y
    exact (he y i).symm.trans (congrFun hi y)
  · simp only [he]
    exact hspan

end Q484.Stopping
