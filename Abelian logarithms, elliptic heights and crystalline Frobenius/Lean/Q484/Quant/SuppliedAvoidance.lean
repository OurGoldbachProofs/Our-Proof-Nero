import Q484.Quant.RealAvoidance
import Q484.Quant.RealSupply
import Q484.Quant.Pool
import Q484.Quant.Cutoff
import Q484.Scales.Avoidance

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Scales Finset

open Filter
theorem supplied_avoidance {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0)
    (p b : ℕ) (hb : 1 ≤ b) (hf : Fintype.card κ ≤ b) :
    ∀ᶠ y : ℝ in atTop, ∀ (F : Set (κ → ℤ)) (w : ℕ), w ≤ b → ∀ (t ε δ : ℝ), 0 < t →
    δ * ‖h e‖ ≤ ε → 0 ≤ δ →
    2 * δ * (2*t) * (2*t) ≤ 1 →
    (∀ f : κ → ℤ, (∀ i, |f i| ≤ (⌊(2:ℝ)^(4*y)⌋₊ : ℤ)) →
      ‖integralForm ℂ f h‖ < ε → ∀ z ∈ equationSpace ℂ F, integralForm ℂ f z = 0) →
    let P := primeWindowSet ⌊y⌋₊
    let L := ∏ l ∈ P, l
    let s := primeInts P
    (L:ℝ)^(2*b) ≤ t^((1:ℝ)/20) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P, l < q) ∧
      ⌈t⌉₊ ≤ q * L^w ∧ q * L^w ≤ 2*⌈t⌉₊ ∧
      t ≤ ((q * L^w : ℕ) : ℝ) ∧ ((q * L^w : ℕ) : ℝ) ≤ 2*t ∧
      ∀ C : ℤ → Submodule ℤ (κ → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions F ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * δ ≤ ‖integralForm ℂ a h‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (real_supply p)
  filter_upwards [real_prime_window,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (N:ℝ)] with y hy h2 hn
  intro F w hw t ε δ ht hδ hd hsep hs P L s hpower
  obtain ⟨l,hl⟩ := hy.2.1
  have hpos : 0 < L := prod_pos fun _ hm => (primeWindow_mem hm).2.2.pos
  have hdiv : l ∣ L := dvd_prod_of_mem (fun i => i) hl
  have hle : ⌊y⌋₊ ≤ L := (primeWindow_mem hl).1.le.trans (Nat.le_of_dvd hpos hdiv)
  obtain ⟨hmax,hc⟩ := hN L ((Nat.le_floor hn).trans hle) _ _ _ _ hle hw hf hb t hpower ht
  exact real_avoidance e h he F ht.le h2 p w hδ hd hsep hs hmax hc

end Q484.Quant

