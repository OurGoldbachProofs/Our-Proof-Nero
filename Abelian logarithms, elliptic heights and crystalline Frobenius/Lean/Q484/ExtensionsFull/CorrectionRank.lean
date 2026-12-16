import Q484.Upper.BoxRankScale
import Q484.Criterion.DiscBadCount

namespace Q484.ExtensionsFull
open Filter Q484.Scales Q484.Smooth Q484.General Q484.Criterion Q484.Upper
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

/-- Charge the exceptional columns once per jet register and the mask once per
letter. The lift is extended by zero outside the finite alphabet. -/
theorem correctionRank {m D : ℕ → ℕ} (scale : PaperScale m D)
    {j : ℕ} (hj : 2 ≤ j) (cc : ℕ) :
    ∀ᶠ i in atTop,
    let M := m i
    let R := smoothR M
    let A := auxU j M
    let β := Fin ⌈X M^3⌉₊
    let x := gridY M
    let n := ⌊R⌋₊^29
    ∀ {K G J W T X : Type} [Field K] [Fintype G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
      (places : Finset W) (corr : Matrix (J × G) (J × G) K)
      (maskCorr : Matrix X X K) (U₀ : Matrix (J × G) (J × G) K)
      (lift : W → BoundedAlphabet (T × (Fin j × β)) j M → Matrix (J × G) (J × G) K)
      (bad : ↥places → ℕ),
      (∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
        bad v * Fintype.card J + (1-U₀).rank + (1-corr).rank) →
      (1-corr).rank * n ≤ 2 * cc * Fintype.card (J × G) →
      (∀ v, bad v * n ≤ Fintype.card G) →
      ((1-U₀).rank:ℝ)*R^31 ≤ (Fintype.card (J × G):ℝ) * (2*(cc:ℝ)) →
      ((1-maskCorr).rank:ℝ)*R^29 ≤ (Fintype.card X:ℝ)*(8*(cc:ℝ)) →
      let limit := Fintype.card (J × G)*(1+2*cc)/n
      let r₁ := Fintype.card X/(8*A^500)
      0 < n ∧
      (∀ v ∈ places, ∀ i, (boundedLift M lift v i).rank ≤ limit + (1-corr).rank) ∧
      (1-corr).rank*n ≤ 2*cc*Fintype.card (J × G) ∧
      limit*n ≤ Fintype.card (J × G)*(1+2*cc) ∧ 1 ≤ A ∧
      r₁ + (waveIndices x).card * (j * (3 * 2^j) * (1-maskCorr).rank) ≤
        Fintype.card X / (4*A^500) ∧
      (waveIndices x).card * (j * (3*2^j) * (Fintype.card (Fin j × β) * ((1+2*cc)+4*cc))) *
        (4*A^500) ≤ n := by
  filter_upwards [boxRankScale scale hj cc] with i h
  intro M R A β x n K G J W T X _ _ _ _ _ _ _ places corr maskCorr U₀ lift bad hl hc hb hU hm limit r₁
  obtain ⟨hR,hstage,hm₀,hsize⟩ := h
  have hn : 0 < n := pow_pos (Nat.floor_pos.mpr hR) _
  obtain ⟨hlift,hbad⟩ := boundedLiftBudget M lift places U₀ corr bad hn le_rfl hl hb (boxFactorLoss hR hU)
  have hm' : ((1-maskCorr).rank:ℝ)*R^29 ≤ (Fintype.card X:ℝ)*((8*cc:ℕ):ℝ) := by
    push_cast
    exact hm
  exact ⟨hn,hlift,hc,hbad,hstage,mask_loss_budget_real hR hstage
    (show r₁ ≤ Fintype.card X / (8*A^500) from le_rfl) hm' hm₀,hsize⟩

/-- Column exceptions transported by a permutation of the finite group. -/
theorem correctionBadCount {G T W : Type} [AddGroup G] [Fintype G] [Fintype T]
    [Nonempty T] {q n : ℕ} (hn : n ≤ q) (accept : W → G → Prop)
    (shift : T → G) (perm : W → Equiv.Perm G)
    (h : ∀ v y, (Finset.univ.filter fun a => ¬ accept v (y + shift a)).card*q ≤ Fintype.card T) :
    ∀ v, (Finset.univ.filter fun y => ¬ accept v (perm v y)).card*n ≤
      Fintype.card (Multiplicative G) := by
  intro v
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)]
  exact (Nat.mul_le_mul_left _ hn).trans (translatedBadCount (accept v) shift (h v) (perm v))

end Q484.ExtensionsFull
