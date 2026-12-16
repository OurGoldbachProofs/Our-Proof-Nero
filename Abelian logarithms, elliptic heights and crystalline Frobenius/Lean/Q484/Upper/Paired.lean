import Q484.Criterion.ConjugatePlaces

namespace Q484.Upper
open Q484.Criterion Finset
open scoped Classical

variable {F G : Type} [Field F] [NumberField F]

noncomputable def paired (f : G → (F →ₐ[ℚ] ℂ)) (s : Finset G) :=
  s.image f ∪ s.image (fun g => conjEmbedding (f g))

theorem paired_conj (f : G → (F →ₐ[ℚ] ℂ)) (s : Finset G) (σ : F →ₐ[ℚ] ℂ) :
    conjEmbedding σ ∈ paired f s ↔ σ ∈ paired f s := by
  have h (τ : F →ₐ[ℚ] ℂ) (ht : τ ∈ paired f s) : conjEmbedding τ ∈ paired f s := by
    rcases mem_union.mp ht with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact mem_union.mpr (Or.inr (mem_image_of_mem _ ha))
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      rw [conjEmbedding_twice]
      exact mem_union.mpr (Or.inl (mem_image_of_mem _ ha))
  exact ⟨fun hx => by simpa using h _ hx, h σ⟩

theorem paired_card (f : G → (F →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : F) (hi : ∀ g, f g i = Complex.I) (s : Finset G) (e : G) (he : e ∉ s) :
    (paired f s).card = 2 * s.card ∧ f e ∉ paired f s ∧ conjEmbedding (f e) ∉ paired f s := by
  have hne (a b : G) : f a ≠ conjEmbedding (f b) := by
    intro h
    have h' := congrArg (fun σ : F →ₐ[ℚ] ℂ => (σ i).im) h
    change (f a i).im = -(f b i).im at h'
    rw [hi, hi, Complex.I_im] at h'
    norm_num at h'
  have hdis : Disjoint (s.image f) (s.image (fun g => conjEmbedding (f g))) := by
    apply Finset.disjoint_left.mpr
    intro σ h1 h2
    obtain ⟨a, _, rfl⟩ := mem_image.mp h1
    obtain ⟨b, _, hb⟩ := mem_image.mp h2
    exact hne a b hb.symm
  have hout : f e ∉ paired f s := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨a, ha, heq⟩ := mem_image.mp h
      exact he (hf heq ▸ ha)
    · obtain ⟨a, _, heq⟩ := mem_image.mp h
      exact hne e a heq.symm
  refine ⟨?_, hout, fun h => hout ((paired_conj f s _).mp h)⟩
  have hinj : Function.Injective (fun g => conjEmbedding (f g)) := (conjEmbedding_involutive F).injective.comp hf
  unfold paired
  rw [card_union_of_disjoint hdis, card_image_of_injective _ hf,
    card_image_of_injective _ hinj, two_mul]

theorem paired_budget (f : G → (F →ₐ[ℚ] ℂ)) (s : Finset G)
    (P cost : ℝ) (q : ℕ) (hP : 0 ≤ P)
    (h : cost + q ≤ (s.card : ℝ) * (2 / (Module.finrank ℚ F : ℝ)) * (P / 3))
    (hcard : (paired f s).card = 2 * s.card) :
    cost ≤ ∑ σ : F →ₐ[ℚ] ℂ, 1 / (Module.finrank ℚ F : ℝ) *
      (if σ ∈ paired f s then P / 3 else -(q : ℝ)) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have decomp (σ : F →ₐ[ℚ] ℂ) :
      1 / (Module.finrank ℚ F : ℝ) * (if σ ∈ paired f s then P / 3 else -(q : ℝ)) =
      (if σ ∈ paired f s then (P / 3 + q) / (Module.finrank ℚ F : ℝ) else 0) -
        (q : ℝ) / (Module.finrank ℚ F : ℝ) := by
    split <;> ring
  simp_rw [decomp]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, AlgHom.card, hcard, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [show (Module.finrank ℚ F : ℝ) * ((q : ℝ) / (Module.finrank ℚ F : ℝ)) = q by field_simp]
  have hq : 0 ≤ (s.card : ℝ) * (2 / (Module.finrank ℚ F : ℝ)) * q := by positivity
  simp only [div_eq_mul_inv] at h hq ⊢
  linarith

end Q484.Upper


