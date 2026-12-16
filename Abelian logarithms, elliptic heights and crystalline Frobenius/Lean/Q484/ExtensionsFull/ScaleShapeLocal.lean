import Q484.FourierCut.NodeNumerics
import Q484.ExtensionsFull.LocalizeFraction
import Q484.Readout.GridComplete
import Q484.Scales.Dyadic

namespace Q484.ExtensionsFull
open Filter Q484.Upper Q484.Scales Q484.Readout Q484.Smooth

theorem scaleFullGridCard {N : ℕ} [NeZero N] (n : ℕ) :
    N ≤ Fintype.card (Multiplicative (FullGrid (Fin n) N)) := by
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (FullGrid (Fin n) N) ≃ _)]
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

theorem scaleLocalize {m D : ℕ → ℕ} (scale : PaperScale m D)
    {j : ℕ} (hj : 2 ≤ j) {a : ℝ} (ha : 0 < a)
    (d : ℕ) (s C : ℝ) (hC : s+20 ≤ C) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let r := ⌈R⌉₊
      let N := (m i)^j
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      let β := Fin ⌈X (m i)^3⌉₊
      let k := j*(⌈X (m i)^3⌉₊*d)
      ∀ {G : Type} [Fintype G], N ≤ Fintype.card G →
      let bad := Fintype.card G / r^8
      ∀ L : ℕ, L ≤ ⌈precision a (m i) (D i)*R^s⌉₊ →
      bad * r^8 ≤ Fintype.card G ∧ 4*r^3*Fintype.card (Fin j × β) ≤ r^8 ∧
      0 < side ∧ side ≤ N ∧ 4*r^3*(4*k*L) ≤ side ∧
      0 < r ∧ 2*r^8 ≤ Fintype.card G ∧
      ∀ {J rank : ℕ}, rank * (2*r^8) ≤ Fintype.card (JetIndex d J × G) →
        rank ≤ bad * (jetIndices d J).card := by
  filter_upwards [boxRegisterCard scale j d, boxFourierWidth scale hj ha s,
    towerSide scale hj ha C 1 le_rfl, scale.grid_dyadic (show 0 < j by omega),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)]
      with i card width sideBound grid hR
  intro R r N side β k G inst hg bad L hL
  change 2 ≤ R at hR
  have hp : 0 < R := by linarith
  have hr : 0 < r := Nat.ceil_pos.mpr hp
  have hceil : (r:ℝ) ≤ R^2 := by
    unfold r
    nlinarith [Nat.ceil_lt_add_one hp.le]
  have hg' : 2*r^8 ≤ Fintype.card G := by
    refine le_trans ?_ hg
    have h : 2*(r:ℝ)^8 ≤ (m i:ℝ)^j := by
      calc
        _ ≤ R*(R^2)^8 := by gcongr
        _ = R^17 := by rw [← pow_mul, ← pow_succ']
        _ ≤ R^20 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ (2:ℝ)^gridS j (m i) * R^20 :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ _ := grid.2
    exact_mod_cast h
  have hk : k ≤ r^3 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using card.2.2
  refine ⟨Nat.div_mul_le_self _ _,card.2.1,sideBound.1,sideBound.2.1,?_,hr,hg',?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL)).trans (width k hk C hC)
  · intro J rank h
    exact localized_fraction hr hg' h

end Q484.ExtensionsFull

