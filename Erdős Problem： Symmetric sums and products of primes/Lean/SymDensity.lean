import SymDefs
open Filter Finset Topology
namespace SymPrime
noncomputable section
open scoped Classical

theorem zero_from_doubled (P : ℕ → Prop) [DecidablePred P]
    (h : Tendsto (fun n : ℕ => (((Ico n (2*n)).filter P).card : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (((range n).filter P).card : ℝ) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const (show 0 < ε/4 by positivity))
  have bound (n : ℕ) :
      (((range n).filter P).card : ℝ) ≤ ε/2 * n + ↑(2*N+2) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hsmall : n ≤ 2*N+2
      · have hn : ((range n).filter P).card ≤ 2*N+2 :=
          (card_filter_le _ _).trans (by rwa [card_range])
        exact le_trans (Nat.cast_le.mpr hn) (le_add_of_nonneg_left (by positivity))
      let m := (n+1)/2
      have hmn : m < n := by dsimp [m]; omega
      have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
      have hmN : N ≤ m := by dsimp [m]; omega
      have hm3 : 3*(m:ℝ) ≤ 2*(n:ℝ) := by
        exact_mod_cast (show 3*m ≤ 2*n by dsimp [m]; omega)
      have hi := (div_lt_iff₀ hm).mp (hN m hmN)
      have cover : (range n).filter P ⊆ (range m).filter P ∪ (Ico m (2*m)).filter P := by
        intro k hk
        obtain ⟨hkn,hkP⟩ := mem_filter.mp hk
        have hkn' := mem_range.mp hkn
        by_cases hkm : k < m
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr hkm,hkP⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr
            ⟨le_of_not_gt hkm, by dsimp [m]; omega⟩,hkP⟩))
      have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card cover).trans (card_union_le _ _))
      rw [Nat.cast_add] at hc
      linarith [ih m hmn,mul_le_mul_of_nonneg_left hm3 he.le]
  have hzero : Tendsto (fun n : ℕ => (↑(2*N+2) : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [eventually_gt_atTop 0,hzero.eventually_lt_const (show 0 < ε/2 by positivity)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hp).mpr
  linarith [bound n,(div_lt_iff₀ hp).mp hn']


private theorem complementary_count {n : ℕ} {t : Finset ℕ} (s : Set ℕ)
    (hc : t.card = n) (hn : 0 < n) :
    ((t.filter (fun k => k ∉ s)).card : ℝ) / n =
      1 - ((t.filter (fun k => k ∈ s)).card : ℝ) / n := by
  have ht := (Finset.card_filter_add_card_filter_not (s := t) (fun k => k ∈ s)).trans hc
  have hn' : (n : ℝ) ≠ 0 := by positivity
  apply eq_sub_iff_add_eq.mpr
  rw [← add_div,add_comm,← Nat.cast_add,ht,div_self hn']

theorem density_complement_zero {s : Set ℕ} (h : density s 1) : density sᶜ 0 := by
  unfold density at *
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_self] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← complementary_count s (card_range n) hn]
  congr 3
  ext k
  simp

theorem density_of_blocks {s : Set ℕ} (h : Tendsto (proportion s) atTop (𝓝 1)) :
    density s 1 := by
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_self] at h'
  have h'' := zero_from_doubled (fun k => k ∉ s) (h'.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (complementary_count (t := Ico n (2*n)) s (by rw [Nat.card_Ico]; omega) hn).symm))
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub h''
  rw [sub_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [complementary_count s (card_range n) hn,sub_sub_cancel]

def goodPrime (k : ℕ) : Prop :=
  0 < k ∧ ∀ i : ℕ, 0 < i → i < k → 0 < productDifference k i

def midpointConvex (k : ℕ) : Prop :=
  0 < k ∧ ∀ i : ℕ, 0 < i → i < k → sumDifference k i < 0

theorem density_mono_zero {s t : Set ℕ} (ht : density t 0) (hs : s ⊆ t) :
    density s 0 := by
  unfold density at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n; positivity
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,hs (mem_filter.mp hk).2⟩

theorem witness_of_harmonic {R : Set ℕ} {L : ℕ → ℕ} {k : ℕ} {σ : ℝ}
    (h : 1 < harmonic R L k σ) : ∃ i : ℕ, radius R L k σ i := by
  by_contra! hn
  have he : (range k).filter (radius R L k σ) = ∅ := by ext i; simp [hn]
  norm_num [harmonic, he] at h

theorem prime_density_zero
    (h : density {k | 1 < harmonic Set.univ id k 1 ∧ 1 < harmonic Set.univ id k (-1)} 1) :
    density {k | goodPrime k} 0 ∧ density {k | midpointConvex k} 0 := by
  have hz := density_complement_zero h
  constructor
  · apply density_mono_zero hz
    intro k hk hyes
    obtain ⟨i,_,hi,hik,_,_,_,hprod⟩ := witness_of_harmonic hyes.2
    have hp := hk.2 i hi hik
    linarith
  · apply density_mono_zero hz
    intro k hk hyes
    obtain ⟨i,_,hi,hik,_,_,hs,_⟩ := witness_of_harmonic hyes.1
    have hp := hk.2 i hi hik
    linarith

#print axioms density_of_blocks
#print axioms prime_density_zero
end
end SymPrime
