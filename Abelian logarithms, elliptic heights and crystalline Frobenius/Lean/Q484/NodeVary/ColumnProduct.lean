import Q484.JointCrystal.CurveBoxProduct
import Q484.Criterion.ColumnRange
import Q484.Stopping.SelectedNodeBudget
import Q484.Upper.Dual

namespace Q484.NodeVary
open Q484.Upper Q484.Main Q484.Stopping Q484.Criterion Q484.Readout Q484.Scales Q484.JointCrystal Filter
open scoped Classical

theorem columnProduct {n k b d : ℕ} {j : ℕ → ℕ}
    (hd : d = Fintype.card (Fin k → Letter (Fin n))) (hk : 0 < k) (hb : b = 100*d*k)
    (hj : ∀ᶠ r in atTop, j r < d) :
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ᶠ r in atTop,
    let D := degree b r (j r)
    ∀ {w N : ℕ} [NeZero N]
      (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
      (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
      w ≤ d → B * A = 1 →
      (∀ i y, |A i y| ≤ (2:ℤ)^Scales.count b r (j r)) →
      ∀ S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N),
      (∀ g : Q484.Upper.CoordinateAut (Fin k → Letter (Fin n)) N,
        D ≤ (S.map g.toAddEquiv.toAddMonoidHom ⊔ (ColumnMap N A).range).index) →
      w ≤ l^k ∧ ∃ enum : Fin (l^k) ≃ (Fin k → Letter (Fin n)),
        ∀ g : Q484.Upper.CoordinateAut (Fin k → Letter (Fin n)) N,
        (D:ℝ)^((1/2:ℝ)+2*(1/(b:ℝ))*k*(w:ℝ)) * (∏ t, ‖fun j => A (enum j) t‖) ≤
          ((S.map g.toAddEquiv.toAddMonoidHom ⊔ (ColumnMap N A).range).index : ℝ) := by
  intro l
  have hpos : 0 < d := by rw [hd]; exact Fintype.card_pos
  have hcard : d = l^k := by
    rw [hd, Fintype.card_fun, Fintype.card_fin]
    simp [l]
  filter_upwards [curveBoxProduct (κ := Fin k → Letter (Fin n)) hpos hk hb hj] with r test
  intro D w N _ A B hw hBA hA S hindex
  let e := (Fintype.equivFinOfCardEq (hd.symm.trans hcard)).symm
  refine ⟨hw.trans_eq hcard,e,?_⟩
  intro g
  have h := test A B hw hBA (fun i y => hA y i)
  rw [hcard] at h
  exact (h e).2 _ (hindex g)

end Q484.NodeVary
#print axioms Q484.NodeVary.columnProduct


