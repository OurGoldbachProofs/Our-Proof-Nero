import Q484.Readout.JetClears

namespace Q484.Readout
open scoped NumberField

variable {n d : ℕ} {F : Type} [Field F]

noncomputable def inflateIndex (e : Fin n ↪ Fin d) (k : Fin n → ℕ) : Fin d → ℕ :=
  Function.extend e k 0

theorem inflateIndex_injective (e : Fin n ↪ Fin d) : Function.Injective (inflateIndex e) := by
  intro k l h
  funext i
  simpa only [inflateIndex, e.injective.extend_apply] using congrFun h (e i)

noncomputable def inflateJet (e : Fin n ↪ Fin d) (a : (Fin n → ℕ) → F) :=
  Function.extend (inflateIndex e) a 0

theorem inflateIndex_sum (e : Fin n ↪ Fin d) (k : Fin n → ℕ) :
    ∑ j, inflateIndex e k j = ∑ i, k i := by
  rw [← Finset.sum_subset (f := inflateIndex e k) (Finset.subset_univ (Finset.univ.map e)) (by
    intro j _ hj
    have hn : j ∉ Set.range e := by simpa using hj
    rw [inflateIndex, Function.extend_apply' _ _ _ hn, Pi.zero_apply])]
  simp only [Finset.sum_map, inflateIndex, e.injective.extend_apply]

theorem inflateIndex_prod (e : Fin n ↪ Fin d) (k : Fin n → ℕ) (w : Fin d → ℂ) :
    ∏ j, w j ^ inflateIndex e k j = ∏ i, w (e i) ^ k i := by
  rw [← Finset.prod_subset (f := fun j => w j ^ inflateIndex e k j) (Finset.subset_univ (Finset.univ.map e)) (by
    intro j _ hj
    have hn : j ∉ Set.range e := by simpa using hj
    rw [inflateIndex, Function.extend_apply' _ _ _ hn, Pi.zero_apply, pow_zero])]
  simp only [Finset.prod_map, inflateIndex, e.injective.extend_apply]

theorem inflateJet_hasSum (σ : F →+* ℂ) (e : Fin n ↪ Fin d) (a : (Fin n → ℕ) → F)
    (w : Fin d → ℂ) {b : ℂ}
    (h : HasSum (fun k => σ (a k) * ∏ i, w (e i) ^ k i) b) :
    HasSum (fun k => σ (inflateJet e a k) * ∏ i, w i ^ k i) b := by
  convert (hasSum_extend_zero (inflateIndex_injective e)).mpr h using 1
  funext k
  by_cases hk : k ∈ Set.range (inflateIndex e)
  · obtain ⟨l, rfl⟩ := hk
    rw [inflateJet, (inflateIndex_injective e).extend_apply, (inflateIndex_injective e).extend_apply,
      inflateIndex_prod]
  · rw [inflateJet, Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    simp

theorem JetClears.inflate [NumberField F] {I J : Ideal (𝓞 F)} {m B : ℕ}
    {a : (Fin n → ℕ) → F} (ha : JetClears I J m B a) (e : Fin n ↪ Fin d) :
    JetClears I J m B (inflateJet e a) := by
  intro k hk
  by_cases h : k ∈ Set.range (inflateIndex e)
  · obtain ⟨l, rfl⟩ := h
    rw [inflateIndex_sum] at hk
    rw [inflateIndex_sum, inflateJet, (inflateIndex_injective e).extend_apply]
    exact ha l hk
  · rw [inflateJet, Function.extend_apply' _ _ _ h]
    intro x _
    exact ⟨0, by simp⟩

end Q484.Readout


