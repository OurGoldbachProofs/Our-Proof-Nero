import Q484.Upper.TowerAlphabetBudget
import Q484.Compression.CosetPowerScale

namespace Q484.Upper
open Q484.Scales Q484.Compression Filter

theorem towerSideDim {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℝ} (ha : 0 < a) (C c : ℝ) (hc : 1 ≤ c) (k₁ : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let B := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      1 ≤ B ∧ B ≤ (m i)^k ∧
      ((B^Fintype.card (Fin k₁):ℕ):ℝ) ≤ 2^(R^(10*c)) ∧
      (B:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^C := by
  filter_upwards [towerAlphabetBudget scale hk ha C (10*c),
    coset_power_scale scale k₁ (2*a) C (10*c) (by linarith)] with i hB hp
  intro R B
  obtain ⟨h₀,h₁,h₂,_⟩ := hB
  refine ⟨h₀,h₁,?_,h₂⟩
  simpa only [Finset.prod_const, Finset.card_univ] using
    (hp (fun _ => B) (fun _ => h₂)).1

theorem towerSide {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℝ} (ha : 0 < a) (C c : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let B := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      1 ≤ B ∧ B ≤ (m i)^k ∧
      ((B^Fintype.card (Fin k):ℕ):ℝ) ≤ 2^(R^(10*c)) ∧
      (B:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^C :=
  towerSideDim scale hk ha C c hc k

end Q484.Upper