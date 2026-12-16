import Q484.Main.SimultaneousBudget
import Q484.Scales.Simultaneous

namespace Q484.Main
open Filter Q484.Scales

/-- The same c works for the archimedean, receiving and incidence
tests at all large levels. No constant depends on the graph. -/
theorem simultaneous_level {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) (n g D : ℕ) :
    ∃ c : ℕ, (n+1)*g ≤ c ∧ ∀ C B : ℕ, ∀ᶠ m : ℕ in atTop,
      let N := m^k
      let q := ⌊(N:ℝ)^ε⌋₊
      let L := ⌈smoothR m^31⌉₊^2
      0 < q ∧ c ≤ L ∧ 3 * (L.choose (g+1) * ((n+1)*C)) < N^2 ∧
      3 * (L*L) < N ∧ (n+1)*(2*B)*q ≤ N^2 ∧
      ∀ T : ℕ, 3*T ≤ N^D → 3 * (T * L.choose c) < q^c := by
  obtain ⟨a,_,hrate⟩ := arch_rate_power ε hε
  obtain ⟨m₀,h₀⟩ := eventually_atTop.1 hrate
  let c := a*D*2+1+(n+1)*g
  refine ⟨c,by unfold c; omega,?_⟩
  intro C B
  filter_upwards [simultaneous_budget hk hε hε' c ((n+1)*C) g,
    simultaneous_budget hk hε hε' c ((n+1)*(2*B)) g,
    eventually_ge_atTop m₀] with m h₁ h₂ hm
  intro N q L
  have hN : m₀ ≤ N := hm.trans (Nat.le_self_pow (by omega : k ≠ 0) m)
  obtain ⟨hq,hpow⟩ := h₀ N hN
  obtain ⟨hc,hL,hi,hd,_⟩ := h₁
  refine ⟨Nat.zero_lt_of_lt hq,hc,?_,hd,h₂.2.2.2.2,?_⟩
  · rw [← Nat.mul_assoc]; exact hi
  · intro T ht
    exact simultaneous_test_budget hq hpow ht hL (by unfold c; omega)

end Q484.Main
