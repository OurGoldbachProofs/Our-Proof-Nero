import Q484.General.Selection

namespace Q484.General
open Q484.Stopping Q484.Scales Filter Module
open Q484.Main (stageSize integralSolutions ConditionedAt choose_nat_eventually
  primeWindowSet primeWindow_mem)
open scoped Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure DenseSelectedAt (e : κ) (x : κ → ℂ) (G : Set (κ → ℤ)) (k : ℕ)
    (p b d r j q : ℕ) (pool : Finset ℕ) : Prop where
  stage : j < d
  close : Metric.infDist x
    (equationSpace ℂ (stageSystem x G d (level b d) (cutoff b) r j) : Set _) ≤
    ((2:ℝ)^((stageSize d (level b d r) j)^5))⁻¹
  basis : let F := stageSystem x G d (level b d) (cutoff b) r j
          0 < finrank ℤ (integralSolutions F) ∧ finrank ℤ (integralSolutions F) ≤ d ∧
          ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
            (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r j) ∧
            equationSpace ℚ F = Submodule.span ℚ
              (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ))
  sampling : ConditionedAt e x
    (stageSystem x G d (level b d) (cutoff b) r j)
    pool p k (stageSize d (level b d r) j) q

  rows : ∀ f ∈ stageSystem x G d (level b d) (cutoff b) r j,
    ∀ i, (f i).natAbs ≤ 2^prevBits b r j

/-- The integer stage, prime pool and auxiliary prime are fixed before
any local complement or Galois element is chosen. -/
theorem dense_selected_sequence (e : κ) (x : κ → ℂ) (hx : x e ≠ 0) (G : Set (κ → ℤ))
    (hG : ∀ f ∈ G, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ G, integralForm ℂ f x = 0)
    {k : ℕ} (hk : 0 < k) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card κ) (hb : 0 < b)
    {c : ℝ} (hc : 0 < c) (P : ℕ → ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, ∀ j < d, P r j ⊆ primeWindowSet (window b r j) ∧
      c * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((P r j).card : ℝ)) :
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, DenseSelectedAt e x G k p b d r (j r) (q r) (P r (j r)) := by
  obtain ⟨j,hN,hD,h⟩ := choose_levels e x hx G hG hz d hd hb
  have hj := h.mono fun _ hh => hh.1
  have hclose := h.mono fun _ hh => hh.2.2.2.1
  have hw := positive_rank e x hx G hG hd hb j hN hclose
  let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
  have hsampling := actual_sampling e x hx hb p k hp hk hj hc (fun r => P r (j r)) (by
    filter_upwards [hj,hP] with r hr hpool
    obtain ⟨hsub,hcard⟩ := hpool _ hr
    exact ⟨fun l hl => ⟨(primeWindow_mem (hsub hl)).1.le,(primeWindow_mem (hsub hl)).2.1⟩,
      fun l hl => (primeWindow_mem (hsub hl)).2.2, hcard⟩) F (hw.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
        (h.mono fun _ hh => hh.2.2.2.2)
  obtain ⟨q,hq⟩ := choose_nat_eventually hsampling
  refine ⟨j,q,hN,hD,?_⟩
  filter_upwards [hj,hclose,hw,hq,eventually_ge_atTop 1] with r hr hcr hwr hqr hr1
  refine ⟨hr,hcr,hwr,hqr,?_⟩
  exact stage_rows x G hG d hd (level b d) (cutoff b) r (j r) (2^prevBits b r (j r))
    (by change 0 < 2^prevBits b r (j r); positivity) (fun _ hi => previous_cutoff hb hr1 hi)

end Q484.General
