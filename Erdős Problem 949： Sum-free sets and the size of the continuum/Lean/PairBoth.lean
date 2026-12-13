import PairStep

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p w z : Y.coord → ℚ} {t : X.coord → ℚ} {j : Y.coord} {u : X.coord}

theorem Twin.side_of_old (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (old : w ∈ left '' X.spectrum ∪ right '' X.spectrum) :
    ∃ b, OnSide D.side w b := by
  rcases old with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
  · refine ⟨false,?_⟩
    intro i hi
    have mem : i ∈ Set.range l := by by_contra hn; exact hi (hl.2 v _ hn)
    obtain ⟨k,rfl⟩ := mem
    exact D.ls k
  · refine ⟨true,?_⟩
    intro i hi
    have mem : i ∈ Set.range r := by by_contra hn; exact hi (hr.2 v _ hn)
    obtain ⟨k,rfl⟩ := mem
    exact D.rs k

theorem pair_endpoints_old (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (C : Centre Y (src ∘ D.fold) side ξ y p j)
    (cover : ∀ a, side (src (D.fold a)) = none → p a ≠ 0 →
      ∃ i k, side (src (D.fold i)) = some false ∧ side (src (D.fold k)) = some true ∧
        p i ≠ 0 ∧ p k ≠ 0 ∧ a ∈ Y.closure i k)
    (ne : l u ≠ r u) (nz : t u ≠ 0)
    (tc : Mixed (side ∘ src) t → Centre X src side ξ y t u)
    (shapes : ∀ v ∈ left '' X.spectrum ∪ right '' X.spectrum,
      Mixed (side ∘ src ∘ D.fold) v → Shape Y (src ∘ D.fold) side ξ x y v)
    (ps : ∃ b, OnSide D.side p b)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
       {left t + right t, -(left t + right t)})
    (neg : p ∉ Y.spectrum) (hw : w ∈ Y.spectrum) (hz : z ∈ Y.spectrum)
    (eq : w+z=p+p) (pj : p j ≠ 0) (zj : z j = p j) :
    w ∈ left '' X.spectrum ∪ right '' X.spectrum ∧
    z ∈ left '' X.spectrum ∪ right '' X.spectrum := by
  have pw : p ≠ w := fun h => neg (h.symm ▸ hw)
  have wj : w j = p j := by
    have h : w j + z j = p j + p j := congrFun eq j
    linarith
  rw [spec] at hw hz
  rcases hw with hw|hw <;> rcases hz with hz|hz
  · exact ⟨hw,hz⟩
  · exact (pair_new_endpoint D T hl hr C cover ne nz tc (shapes w hw) ps
      (D.side_of_old hl hr hw) hz ((add_comm z w).trans eq) pj wj).elim
  · exact (pair_new_endpoint D T hl hr C cover ne nz tc (shapes z hz) ps
      (D.side_of_old hl hr hz) hw eq pj zj).elim
  · exact (pair_two_new hw hz eq pj pw).elim

#print axioms pair_endpoints_old
end E949.History
