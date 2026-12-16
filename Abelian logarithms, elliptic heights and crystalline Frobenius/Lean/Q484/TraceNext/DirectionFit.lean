import Q484.TraceNext.DirectionActual
import Q484.TraceFull.FloorScale
import Q484.Upper.ResolvedCard
import Q484.NodeVary.Frequency

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Q484.Tensor Filter
open Q484.TraceFull Asymptotics
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem directionFit {m : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (m i : ℝ)))
    (k l : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, let ι := Fin k → Fin l
    ∀ {N : ℕ} [NeZero N] {W : Submodule ℚ (ι → ℚ)}
      (S : AddSubgroup (ι → ZMod N)) (enum : Fin (l^k) ≃ ι)
      (x : EuclideanSpace ℂ ι) (δ : ℝ),
      N = m r ^ k → S.index = m r → satisfies S (D r) η W →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      ∃ (w : ℕ) (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ),
      0 < w ∧ w ≤ l^k ∧ B * A = 1 ∧
      Function.LeftInverse (ColumnMap N B) (ColumnMap N A) ∧
      let t := 2 * exponent l k * k
      let d := (S ⊔ (ColumnMap N A).range).index
      let X := fun j i => A (enum i) j
      FrequencyBudget S (ColumnMap N A).range d ∧
      (∀ j, X j ≠ 0) ∧ 0 < d ∧
      (∀ {C : Type} [Fintype C],
        ((S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)) ≃ C) →
        Fintype.card C * N^w * d = N^(l^k)) ∧
      (⌊D r⌋₊:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (d:ℝ) ∧
      ∀ a : Fin w,
      let q := sideMultiplier (fun j => ‖X j‖) ⌊D r⌋₊ t η
      (∀ i, 0 < q i) ∧
      (∃ v : Fin w → ℂ,
        (∀ y ∈ gridFrequencySet N d q a, ∀ z ∈ gridFrequencySet N d q a,
          y ≠ z → (2 : ℝ)^(-(m r : ℝ)^4) ≤ ‖tangentPairing v y - tangentPairing v z‖) ∧
        (∀ y ∈ gridFrequencySet N d q a, ‖tangentPairing v y‖ ≤ (2 : ℝ)^((m r)^4)) ∧
        ‖x - WithLp.toLp 2 (fun i => ∑ j, (A i j : ℂ)*v j)‖ ≤
          δ + Real.sqrt (Fintype.card ι) * (2 : ℝ)^(-2*(m r : ℝ)^3)) ∧
      let ε := (2 : ℝ)^(-(m r : ℝ)^4)
      ∃ (u : Fin w → ℂ) (M : ℕ),
        (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
        (∀ y ∈ gridFrequencySet N d q a,
          ‖tangentPairing u y‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(y i : ℂ)‖ ≤
            (2:ℝ)^((m r)^4)) ∧
        ∀ i, ‖x i - ∑ j, (A i j : ℂ)*u j‖ +
          ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) *
            (2*(M : ℝ)+1)^Fintype.card (Fin w) * ∑ j, ‖(A i j : ℂ)‖ ≤
              δ + (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [directionActual (floor_scale hm hd hr hl) k l hη, floor_compare hd]
    with r h hf
  intro ι N _ W S enum x δ hN hi hs hdist hx
  have hs' : satisfies S (⌊D r⌋₊:ℝ) η W := by
    obtain ⟨w,hw,v,hprod⟩ := hs
    refine ⟨w,hw,v,le_trans ?_ hprod⟩
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hf.2.1 (by unfold exponent; positivity))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨w,A,B,hw,width,hBA,hsplit,hbudget,ha⟩ := h S enum x δ hN hi hs' hdist hx
  obtain ⟨hcard,_,hv⟩ := resolvedCard S A enum B hBA
  refine ⟨w,A,B,hw,width,hBA,hsplit,Q484.NodeVary.frequency S _,hv,
    AddSubgroup.index_pos,?_,hbudget,ha⟩
  intro C _ cosets
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_congr cosets,
    Nat.card_eq_fintype_card] at hcard
  rw [mul_assoc,mul_comm (N^w)]
  exact hcard

end Q484.TraceNext
