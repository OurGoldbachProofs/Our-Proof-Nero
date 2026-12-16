import Q484.Local.LocalizeDen

namespace Q484.PositiveSection
open NumberField IsDedekindDomain Q484.Local
open scoped NumberField

theorem letterGoodFiniteDen {F X : Type} [Field F] [NumberField F] [Fintype X]
    (v : FinitePlace F) (z : X → F) (B : ℝ) (hB : 1 ≤ B)
    (hz : ∀ i, v (z i) ≤ B) :
    ∃ r : 𝓞 F, 1 ≤ B * v (algebraMap (𝓞 F) F r) ∧
      ∀ i, ∃ b : 𝓞 F, algebraMap (𝓞 F) F r * z i = algebraMap (𝓞 F) F b := by
  classical
  let u : Option X → F := fun i => i.elim 1 z
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (u i))
    Finset.univ_nonempty
  have h1 : 1 ≤ v (u m) := by simpa [u] using hm none (Finset.mem_univ _)
  have hpos := lt_of_lt_of_le zero_lt_one h1
  have hle : v (u m) ≤ B := by
    cases m with
    | none => simpa [u] using hB
    | some i => exact hz i
  have hval (i : Option X) : v.maximalIdeal.valuation F (u i / u m) ≤ 1 := by
    have h : FinitePlace.mk v.maximalIdeal (u i / u m) ≤ 1 := by
      rw [FinitePlace.mk_maximalIdeal, map_div₀, div_le_iff₀ hpos, one_mul]
      exact hm _ (Finset.mem_univ _)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).mp (by exact_mod_cast h)
  obtain ⟨a,ha,b,hb⟩ := localizeDen v.maximalIdeal (fun i => u i / u m) hval
  have hu : v (algebraMap (𝓞 F) F a) = 1 := by
    have ht : FinitePlace.mk v.maximalIdeal (algebraMap (𝓞 F) F a) = 1 := by
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
      v.maximalIdeal.valuation_of_algebraMap,
        (v.maximalIdeal.intValuation_eq_one_iff_mem_primeCompl a).mpr ha]
      simp
    rwa [FinitePlace.mk_maximalIdeal] at ht
  have he : algebraMap (𝓞 F) F a * (1 / u m) = algebraMap (𝓞 F) F (b none) := hb none
  refine ⟨b none, ?_, fun i => ⟨b (some i), ?_⟩⟩
  · rw [← he, map_mul, hu, one_mul, map_div₀, map_one, one_div, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (by simpa using hle)
  · rw [← he, ← hb (some i)]
    change _ = algebraMap (𝓞 F) F a * (z i / u m)
    ring

end Q484.PositiveSection
