import Q484.Upper.LatticeFrequencyLimit
import Q484.Upper.LatticeFrequencySize
import Q484.Upper.LatticeFrequencyCost

namespace Q484.Upper
open Q484.Compression Q484.Readout Filter

theorem frequencyPackage (k₁ c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {N d n₀ : ℕ} [NeZero N], N = m^k₁ → n₀ ≤ c →
    ∀ (q : Fin n₀ → ℕ) [∀ i, NeZero (N*q i)] (a : Fin n₀),
    tileRows d (∏ j, q j) ≤ m^c → (∀ i, q i ≤ m^c) →
    ∀ {σ G : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ)
      (A₀ : Matrix G (Fin n₀) ℤ) (u : Fin n₀ → ℂ) (target : G → ℂ) (δ : ℝ),
    (∀ g i, ‖(A₀ g i : ℂ)‖ ≤ 2^(m^2)) →
    (∀ i, ‖u i‖ ≤ 2^(m^2)) →
    (2 : ℝ)^(-(m:ℝ)^4/2) ≤ δ →
    (∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ ≤ δ/2) →
    let ε := (2:ℝ)^(-(m:ℝ)^4)/3
    ∃ M : ℕ,
      (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
      (∀ j, ∀ x ∈ gridFrequencySet N d q a,
        ‖gridLabelB full (fun _ => u) j x‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
          (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤
            (2:ℝ)^(m^4)) ∧
      ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ +
        ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) * (2*(M : ℝ)+1)^Fintype.card (Fin n₀) *
          ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ := by
  filter_upwards [latticeFrequencySize k₁ c, eventually_ge_atTop 4, eventually_ge_atTop c]
    with m size hm hc
  intro N d n₀ _ hN hn q _ a ht hq σ G _ _ full A₀ u target δ hA hu hd htarget ε
  obtain ⟨M,hw,hcard,hM,_⟩ := size hN hn q a ht hq
  have he : 3*ε = (2 : ℝ)^(-(m : ℝ)^4) := by unfold ε; ring
  have he' : 3*ε ≤ 1 := by
    rw [he]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity))
  refine ⟨M,hw,latticeFrequencyLimit hm (hn.trans hc) (fun _ i => hu i) hM hcard hw he',?_⟩
  exact latticeFrequencyCost A₀ u target hm (by exact_mod_cast hcard) (by exact_mod_cast hM)
    (hn.trans hc) hA he hd htarget

end Q484.Upper
