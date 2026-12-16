import Q484.Quant.WindowProduct
import Q484.Quant.Conditioned
import Q484.Quant.Adjacent

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical

theorem power_sampling {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0)
    (p b k u : ℕ) (hp : p.Prime) (hb : 1 ≤ b) (hk : 0 < k) (hf : Fintype.card κ ≤ b)
    {C : ℝ} (hC : 0 < C) (hscale : ScaleBound b u C) :
    ∀ᶠ y : ℝ in atTop, ∀ Y : ℝ, y ≤ Y → ∀ j < u,
    ∀ (F : Set (κ → ℤ)), 0 < Module.finrank ℤ (integralSolutions F) →
    Module.finrank ℤ (integralSolutions F) ≤ b →
    (∀ f : κ → ℤ, (∀ i, |f i| ≤ (⌊(2:ℝ)^(4*y)⌋₊ : ℤ)) →
      ‖integralForm ℂ f h‖ < stageError 1 (naturalLevel C Y (j+1)) 0 →
      ∀ z ∈ equationSpace ℂ F, integralForm ℂ f z = 0) →
    let P := primeWindowSet ⌊y⌋₊
    ∃ q : ℕ, ConditionedAt e h F P p k (naturalLevel C Y j) q ∧
      powerLevel C Y j ≤ (sampledIndex F P q : ℝ) ∧
      (sampledIndex F P q : ℝ) ≤ 2*powerLevel C Y j := by

  obtain ⟨n₀,hcond⟩ := conditioned e h he p b k hp hb hk hf
  have hl : ∀ᶠ y : ℝ in atTop, ∀ i ∈ Finset.range u, ∀ Y : ℝ, y ≤ Y →
      2 ≤ powerLevel C Y (i+1) ∧ n₀ ≤ naturalLevel C Y (i+1) := by
    apply (eventually_all_finset _).mpr
    intro i _
    have h₁ := (powerLevel_tendsto hC (i+1)).eventually (eventually_ge_atTop 2)
    have h₂ := (naturalLevel_tendsto hC (i+1)).eventually (eventually_ge_atTop n₀)
    obtain ⟨a,ha⟩ := eventually_atTop.mp (h₁.and h₂)
    exact (eventually_ge_atTop a).mono fun _ h _ h' => ha _ (h.trans h')

  filter_upwards [hcond,hl,window_product,real_prime_window,eventually_ge_atTop (2:ℝ)]
    with y hc hlarge hw hpr hy
  intro Y hY j hj F hw₁ hw₂ hs P
  let L := ∏ l ∈ P, l
  obtain ⟨h2,hn⟩ := hlarge j (Finset.mem_range.mpr hj) Y hY
  have h0 : 0 ≤ y := by linarith
  have hL : 2 ≤ L := by
    obtain ⟨l,hl⟩ := hpr.2.1
    have hpos : 0 < L := Finset.prod_pos fun _ hm => (primeWindow_mem hm).2.2.pos
    exact (primeWindow_mem hl).2.2.two_le.trans
      (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun i => i) hl))
  have hpow := hscale.2 (j+1) hj Y y (L:ℝ) h0 hY hw.1 hw.2.2
  obtain ⟨ha,hb'⟩ := adjacent_bounds hC (h0.trans hY) j h2
  obtain ⟨hu,hsmall,hcost⟩ := adjacent_cost j L b _ hL hb hf hpow
  exact hc _ hn F _ hw₁ hw₂ ha hb' hs hcost hu hsmall

end Q484.Quant



