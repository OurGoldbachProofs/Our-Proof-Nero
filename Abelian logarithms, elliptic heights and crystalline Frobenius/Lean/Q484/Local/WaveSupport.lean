import Q484.Local.WaveMaximum
import Q484.Local.GroupedCorrection

namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

variable {F V D S : Type} [Field F] [NumberField F] [Fintype S] [Fintype D]
  {t : ℕ}

theorem waveSupport (raw : S → Matrix (Fin t × D) (Fin t × D) (MvPolynomial V F))
    (B c : ℕ) (b : FinitePlace F → ℝ) (hb : ∀ l, 0 ≤ b l)
    (bad : FinitePlace F → Finset (Fin t)) (hc : ∀ l, (bad l).card ≤ c)
    (reg : ∀ (l : FinitePlace F) u d i, i ∉ bad l → ∀ k r,
      l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l) :
    ∃ (s : Finset (FinitePlace F)) (bad' : FinitePlace F → Finset (Fin t)),
      (∀ l, (bad' l).card ≤ c) ∧
      (∀ l, l ∉ s → bad' l = ∅) ∧
      (∀ (l : FinitePlace F), l ∉ s → l ((2 : F)^B) = 1) ∧
      (∀ l, l ∉ s → waveMf raw l = 1) ∧
      (∀ (l : FinitePlace F) u d i, i ∉ bad' l → ∀ k r,
        l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l) := by
  classical
  have hm := rowMf_finite (waveSamples raw)
  have ht := FinitePlace.hasFiniteMulSupport (show (2 : F)^B ≠ 0 from pow_ne_zero _ (by norm_num))
  let s := hm.toFinset ∪ ht.toFinset
  have one (l : FinitePlace F) (hl : l ∉ s) : waveMf raw l = 1 := by
    by_contra h
    exact hl (Finset.mem_union_left _ (hm.mem_toFinset.mpr h))
  refine ⟨s, fun l => if l ∈ s then bad l else ∅, ?_, ?_, ?_, one, ?_⟩
  · intro l
    change (if l ∈ s then bad l else ∅).card ≤ c
    split
    · exact hc l
    · simp
  · intro l hl
    exact if_neg hl
  · intro l hl
    by_contra h
    exact hl (Finset.mem_union_right _ (ht.mem_toFinset.mpr h))
  · intro l u d i hi k r
    by_cases hl : l ∈ s
    · simp only [hl, ↓reduceIte] at hi
      exact reg l u d i hi k r
    · refine (wave_full_f raw l u d i k r).trans ?_
      rw [one l hl]
      exact Real.one_le_rpow (by norm_num) (hb l)


theorem waveRowCost (raw : S → Matrix (Fin t × D) (Fin t × D) (MvPolynomial V F))
    (i : Fin t) (H : ℝ)
    (h : jointEnvelope (K := F) (fun z => ∃ u k r d, (raw u (i,k) (i,r)).coeff d = z) H)
    (s : Finset (FinitePlace F)) :
    coefficientCost s (waveF raw i) (waveA raw i) ≤ H := by
  obtain ⟨f, a, hf, ha, bf, ba, cost⟩ := h
  have aux (v : F → ℝ) (C : ℝ) (hp : 0 ≤ C)
      (hv : ∀ u k r d, v ((raw u (i,k) (i,r)).coeff d) ≤ Real.exp C) :
      waveCost raw i v ≤ C := by
    unfold waveCost
    have h1 := rowMaximum_one (fun _ : Fin 1 => waveSamples raw i) v
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le h1)).mpr
    rcases rowMaximum_cases (fun _ : Fin 1 => waveSamples raw i) v with he | ⟨_, j, he⟩
    · rw [he]
      exact Real.one_le_exp_iff.mpr hp
    · rw [he]
      exact hv j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.val
  apply le_trans _ (cost s)
  unfold coefficientCost
  refine add_le_add (Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact aux l (f l) (hf l) (fun u k r d => bf l _ ⟨u,k,r,d,rfl⟩)
  · apply aux l (a l) (ha l)
    intro u k r d
    simpa only [InfinitePlace.norm_embedding_eq] using ba l _ ⟨u,k,r,d,rfl⟩

end Q484.Local
