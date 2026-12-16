import Mathlib

open Filter Topology

namespace Q473Plus.Volume

/-- The real weight is ε times the length of the primitive ray.
Order zero denotes infinite order. -/
def MarkedIndex (s : ℕ) (weight : ℝ) (e : ℕ) : Prop :=
  0 < e ∧ (e < s ∨ (s = 0 ∧ weight * e < 1))

theorem markedPowers_finite {G : Type*} [Group G] (T : G)
    {weight : ℝ} (hw : 0 < weight) :
    ∃ powers : Finset ℕ, (∀ a ∈ powers, 0 < a ∧ T ^ a ≠ 1) ∧
      ∀ e, MarkedIndex (orderOf T) weight e → e ∈ powers := by
  classical
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / weight)
  refine ⟨(Finset.range (orderOf T + b)).filter (MarkedIndex (orderOf T) weight),
    ?_, ?_⟩
  · intro a ha
    obtain ⟨hp, h⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨hp, fun he => ?_⟩
    have hd := orderOf_dvd_of_pow_eq_one he
    rcases h with h | ⟨h, _⟩
    · exact (Nat.not_le_of_lt h) (Nat.le_of_dvd hp hd)
    · rw [h, zero_dvd_iff] at hd
      exact hp.ne' hd
  · intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, he⟩
    rcases he.2 with h | ⟨_, h⟩
    · omega
    · have hlt : (e : ℝ) < 1 / weight :=
        (lt_div_iff₀ hw).mpr (by rwa [mul_comm])
      have heb : e < b := by exact_mod_cast hlt.trans hb
      omega

noncomputable def fixedSheets {S : Type*} [Fintype S] (σ : Equiv.Perm S)
    (a : ℕ) : Finset S := by
  classical
  exact Finset.univ.filter fun x => (σ ^ a) x = x

theorem markedSheetCount_le {C S : Type*} [Fintype S]
    (marked : Finset C) (sheets : C → Finset S) (e deg : C → ℕ)
    (σ : Equiv.Perm S) (powers : Finset ℕ)
    (hdis : (marked : Set C).PairwiseDisjoint sheets)
    (hcard : ∀ c ∈ marked, (sheets c).card = e c * deg c)
    (hcycle : ∀ c ∈ marked, ∀ x ∈ sheets c, (σ ^ e c) x = x)
    (hp : ∀ c ∈ marked, e c ∈ powers) :
    ∑ c ∈ marked, e c * deg c ≤ ∑ a ∈ powers, (fixedSheets σ a).card := by
  classical
  calc
    _ = ∑ c ∈ marked, (sheets c).card :=
      Finset.sum_congr rfl fun c hc => (hcard c hc).symm
    _ = (marked.biUnion sheets).card := (Finset.card_biUnion hdis).symm
    _ ≤ (powers.biUnion (fixedSheets σ)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨e c, hp c hc, by
        simpa [fixedSheets] using hcycle c hc x hxc⟩
    _ ≤ _ := Finset.card_biUnion_le

theorem markedSheetRatio_tendsto_zero {G : Type*} [Group G] (T : G)
    {weight : ℝ} (hw : 0 < weight)
    {C S : ℕ → Type*} [∀ n, Fintype (S n)]
    (marked : ∀ n, Finset (C n)) (sheets : ∀ n, C n → Finset (S n))
    (e deg : ∀ n, C n → ℕ) (σ : ∀ n, Equiv.Perm (S n)) (d : ℕ → ℕ)
    (hdis : ∀ n, (marked n : Set (C n)).PairwiseDisjoint (sheets n))
    (hcard : ∀ n c, c ∈ marked n → (sheets n c).card = e n c * deg n c)
    (hcycle : ∀ n c, c ∈ marked n → ∀ x ∈ sheets n c, (σ n ^ e n c) x = x)
    (hmark : ∀ n c, c ∈ marked n → MarkedIndex (orderOf T) weight (e n c))
    (hfix : ∀ a : ℕ, 0 < a → T ^ a ≠ 1 →
      Tendsto (fun n => ((fixedSheets (σ n) a).card : ℝ) / d n) atTop (𝓝 0)) :
    Tendsto (fun n => ((∑ c ∈ marked n, e n c * deg n c : ℕ) : ℝ) / d n)
      atTop (𝓝 0) := by
  classical
  obtain ⟨powers, hgood, hmem⟩ := markedPowers_finite T hw
  have hu : Tendsto (fun n => ∑ a ∈ powers,
      ((fixedSheets (σ n) a).card : ℝ) / d n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum powers
      (fun a ha => hfix a (hgood a ha).1 (hgood a ha).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => by positivity) ?_
  intro n
  change ((∑ c ∈ marked n, e n c * deg n c : ℕ) : ℝ) / d n ≤
    ∑ a ∈ powers, ((fixedSheets (σ n) a).card : ℝ) / d n
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast markedSheetCount_le (marked n) (sheets n) (e n) (deg n)
    (σ n) powers (hdis n) (hcard n) (hcycle n)
    (fun c hc => hmem _ (hmark n c hc))

end Q473Plus.Volume
