import Q484.Upper.BoxRegisterCard
import Q484.Upper.BoxFourierWidth
import Q484.Upper.TowerSide
import Q484.FourierCut.NodeGridBounds

namespace Q484.FourierCut
open Q484.Upper Q484.Scales Q484.MovingCompare Filter
set_option maxHeartbeats 1800000

theorem node_numerics {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a)
    (e : ℕ) (d d₀ : ℕ) (hd : k+75 ≤ d₀)
    {T : ℝ} (hT : 0 ≤ T) (s C : ℝ) (hC : s+20 ≤ C) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let P₀ := P
      let H := ⌈P₀ * R^((d₀+6:ℕ):ℝ)⌉₊
      let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
      let L := ⌈P * R^s⌉₊
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      let J₀ := m i * ⌈R⌉₊^(k+65)
      let β := Fin ⌈X (m i)^3⌉₊
      let t := Fintype.card (Fin k × β)
      let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
      let Wmax := (2:ℝ)^(P*R^((d₀+10:ℕ):ℝ))
      2 ≤ R ∧ 4*⌈R⌉₊^3*t ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ m i^k ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k × β × Fin d) →
        4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m i^2 → mass^t ≤ Wmax ∧
        (t:ℝ)*(1/2:ℝ)^q*(mass*(1+(m i:ℝ)^e*L)^J₀+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P)) := by
  filter_upwards [boxRegisterCard scale k d, boxFourierWidth scale hk ha s,
    towerSide scale hk ha C 1 le_rfl,
    eventual_node_grid_bounds scale e d k d₀ hd ha.le hT,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)]
    with i card width sideBound grid hR
  intro R P P₀ H q L side J₀ β t mass Wmax
  obtain ⟨h₁,h₂,h₃⟩ := card
  refine ⟨hR,h₂,sideBound.1,sideBound.2.1,?_,by unfold Wmax; positivity,?_⟩
  · intro k₃ e
    have he := Fintype.card_congr e
    rw [Fintype.card_fin] at he
    exact width k₃ (he.le.trans h₃) C hC
  · exact fun hL => grid t L J₀ h₁ hL (Nat.le_succ _)

theorem node_numerics_precise {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a)
    (e : ℕ) (d d₀ : ℕ) (hd : k+75 ≤ d₀)
    {T : ℝ} (hT : 0 ≤ T) (s C : ℝ) (hC : s+20 ≤ C) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let P₀ := P
      let H := ⌈P₀ * R^((d₀+6:ℕ):ℝ)⌉₊
      let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
      let L := ⌈P * R^s⌉₊
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      let J₀ := m i * ⌈R⌉₊^(k+65)
      let β := Fin ⌈X (m i)^3⌉₊
      let t := Fintype.card (Fin k × β)
      let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
      let Wmax := (2:ℝ)^(P*R^((d₀+10:ℕ):ℝ))
      2 ≤ R ∧ 4*⌈R⌉₊^3*t ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ m i^k ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin k × β × Fin d) →
        4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m i^2 → mass^t ≤ Wmax ∧
        (t:ℝ)*(1/2:ℝ)^q*(mass*(1+(m i:ℝ)^e*L)^J₀+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P*R^T)) := by
  filter_upwards [boxRegisterCard scale k d, boxFourierWidth scale hk ha s,
    towerSide scale hk ha C 1 le_rfl,
    eventual_node_grid_bounds_precise scale e d k d₀ hd ha.le hT (le_refl T),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)]
    with i card width sideBound grid hR
  intro R P P₀ H q L side J₀ β t mass Wmax
  obtain ⟨h₁,h₂,h₃⟩ := card
  refine ⟨hR,h₂,sideBound.1,sideBound.2.1,?_,by unfold Wmax; positivity,?_⟩
  · intro k₃ e
    have he := Fintype.card_congr e
    rw [Fintype.card_fin] at he
    exact width k₃ (he.le.trans h₃) C hC
  · exact fun hL => grid t L J₀ h₁ hL (Nat.le_succ _)
end Q484.FourierCut


