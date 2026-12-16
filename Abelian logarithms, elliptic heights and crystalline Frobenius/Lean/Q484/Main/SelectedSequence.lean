import Q484.Main.PositiveRank
import Q484.Main.PrimeStability
import Q484.Stopping.ActualSampling

namespace Q484.Main
open Q484.Stopping Q484.Scales Q484.Readout Filter Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem choose_nat_eventually {P : ℕ → ℕ → Prop} (h : ∀ᶠ n in atTop, ∃ j, P n j) :
    ∃ g : ℕ → ℕ, ∀ᶠ n in atTop, P n (g n) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  choose g hg using fun n => ha (max a n) (le_max_left a n)
  refine ⟨g,?_⟩
  filter_upwards [eventually_ge_atTop a] with n hn
  simpa only [max_eq_right hn] using hg n

noncomputable def sampledIndex {κ : Type} [Fintype κ] (F : Set (κ → ℤ))
    (P : Finset ℕ) (q : ℕ) := q * (∏ l ∈ P, l) ^ finrank ℤ (integralSolutions F)

def ConditionedAt {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (h : κ → ℂ)
    (F : Set (κ → ℤ)) (P : Finset ℕ) (p k n q : ℕ) : Prop :=
  q.Prime ∧ p < q ∧ (∀ l ∈ P, l < q) ∧
    let m := sampledIndex F P q
    let N := m ^ k
    n ≤ m ∧ m ≤ 2 * n ∧ 0 < N ∧ ∃ (hqN : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val),
        (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
        let S := samplingSubgroup e P hqN hd C
        S.index = m ∧ ¬ p ∣ m ∧ ∀ [NeZero N] [Fintype S], sampledBounds h m k N S

structure SelectedAt (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (p b d r j q : ℕ) : Prop where
  stage : j < d
  close : Metric.infDist (sample k τ U v)
    (equationSpace ℂ (stageSystem k τ U v d (level b d) (cutoff b) r j) : Set _) ≤
    ((2:ℝ)^((stageSize d (level b d r) j)^5))⁻¹
  basis : let F := stageSystem k τ U v d (level b d) (cutoff b) r j
          0 < finrank ℤ (integralSolutions F) ∧ finrank ℤ (integralSolutions F) ≤ d ∧
          ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
            (∀ i y, |(B i : (Fin k → Letter ι) → ℤ) y| ≤ (2:ℤ)^Scales.count b r j) ∧
            equationSpace ℚ F = Submodule.span ℚ
              (Set.range fun i => fun y => ((B i : (Fin k → Letter ι) → ℤ) y : ℚ))
  sampling : ConditionedAt (fun _ : Fin k => (Sum.inl () : Letter ι)) (sample k τ U v)
    (stageSystem k τ U v d (level b d) (cutoff b) r j)
    (primeWindowSet (window b r j)) p k (stageSize d (level b d r) j) q

/-- The integer stage, prime pool and auxiliary prime are fixed before
any local complement or Galois element is chosen. -/
theorem selected_sequence {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card (Fin k → Letter ι)) (hb : 0 < b) :
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r) := by
  obtain ⟨j,hN,hD,h⟩ := choose_levels k hτ U v d hd hb
  have hj := h.mono fun _ hh => hh.1
  have hc := h.mono fun _ hh => hh.2.2.2.1
  have hw := positive_rank k hτ U v hd hb j hN hc
  let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
  let P := fun r => primeWindowSet (window b r (j r))
  let e : Fin k → Letter ι := fun _ => Sum.inl ()
  have he : sample k τ U v e ≠ 0 := by
    change (∏ _ : Fin k, τ) ≠ 0
    simpa using pow_ne_zero k hτ
  have hsampling := actual_sampling e (sample k τ U v) he hb p k hp hk hj
    (show (0:ℝ) < 1 by norm_num) P (Eventually.of_forall fun r => by
      refine ⟨fun l hl => ⟨(primeWindow_mem hl).1.le,(primeWindow_mem hl).2.1⟩,
        fun l hl => (primeWindow_mem hl).2.2, ?_⟩
      rw [one_mul]
      exact le_rfl) F (hw.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
        (h.mono fun _ hh => hh.2.2.2.2)
  obtain ⟨q,hq⟩ := choose_nat_eventually hsampling
  refine ⟨j,q,hN,hD,?_⟩
  filter_upwards [hj,hc,hw,hq] with r hr hcr hwr hqr
  exact ⟨hr,hcr,hwr,hqr⟩

end Q484.Main

