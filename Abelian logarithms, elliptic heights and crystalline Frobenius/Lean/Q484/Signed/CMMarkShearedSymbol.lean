import Q484.Signed.CMMarkShearedToeplitz
import Q484.Signed.CMMarkShearMap

namespace Q484.Signed
open MvPolynomial Q484.HeightGrid Q484.Height
variable {I T F Z : Type} [Field F] {m : ℕ}

noncomputable def cmShearedSymbol (S : Finset (Fin m → ℕ))
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (W : ↥S → MarkSeries I T F Z) (c : I → F) (J cut : ℕ) (u : Fin m → ℕ) :=
  ∑ h ∈ Finset.range (cut+1), ∑ k ∈ Finset.range (2*J+1),
    if h+k ≤ cut then ∑ t : ↥S, (W t).layer c h * cmShearCoeff P t.val u k else 0

variable (S : Finset (Fin m → ℕ))
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (W : ↥S → MarkSeries I T F Z) (c : I → F) (J cut : ℕ) (u : Fin m → ℕ)

theorem cm_sheared_symbol_eval {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : MvPolynomial (MarkParam I T) F →+* K) :
    φ (cmShearedSymbol S P W c J cut u) =
      cmShearedCoefficient S (fun i => (P i).map (MvPolynomial.map φ)) W c φ J cut u := by
  classical
  simp only [cmShearedSymbol,cmShearedCoefficient,cmShearedCut,map_sum,apply_ite φ,map_zero,
    map_mul, cm_shear_entry_map]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  split
  · rw [← Finset.sum_attach S (fun t => (if ht : t ∈ S then φ ((W ⟨t,ht⟩).layer c h) else 0) *
      φ (cmShearCoeff P t u k))]
    exact Finset.sum_congr rfl fun t _ => by simp only [dite_eq_left t.property]
  · rfl

theorem cm_sheared_symbol_degree (d e : ℕ)
    (hw : ∀ t h, h ≤ cut → ∀ b ∈ (W t).terms h, ((W t).jet h b).totalDegree ≤ d)
    (hp : ∀ t : ↥S, ∀ k, (cmShearCoeff P t.val u k).totalDegree ≤ e) :
    (cmShearedSymbol S P W c J cut u).totalDegree ≤ cut+d+e := by
  unfold cmShearedSymbol
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h hh => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  split
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    have hn := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
    have hl : ((W t).layer c h).totalDegree ≤ h+d :=
      markedCoordinate_degree h d ((W t).terms h) ((W t).jet h) c ((W t).index h) (hw t h hn)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hl.trans (Nat.add_le_add_right hn d)) (hp t k))
  · simp

theorem cm_sheared_symbol_clear [NumberField F] (base N factor d j : ℕ)
    (hw : ∀ t, (W t).layerIntegral c base N factor cut d j)
    (hp : ∀ t : ↥S, ∀ k, clearsGrid 1 (cmShearCoeff P t.val u k)) :
    clearsGrid (jetDenominator base N factor cut d j) (cmShearedSymbol S P W c J cut u) := by
  unfold cmShearedSymbol
  apply clearsGrid.sum
  intro h hh
  apply clearsGrid.sum
  intro k _
  split
  · apply clearsGrid.sum
    intro t _
    have hl : clearsGrid (jetDenominator base N factor cut d j) ((W t).layer c h) := by
      refine clearsGrid.sum _ ((W t).terms h) ((W t).term c h) ?_
      intro b hb
      obtain ⟨o,r,v,w,h₁,h₂,h₃,h₄,h₅,hc⟩ :=
        (hw t).toIntegral h (Nat.le_of_lt_succ (Finset.mem_range.mp hh)) b hb
      exact hc.dvd (jet_common_denom o factor base N cut d j r v w h₁ h₂ h₃ h₄ h₅)
    simpa only [mul_one] using hl.mul (hp t k)
  · exact ⟨0, by simp⟩

end Q484.Signed
