import Q484.Criterion.OriginalCover

namespace Q484.Tensor
open NumberField Q484.Criterion Q484.Readout
open scoped NumberField

private theorem uniform_gap {α : Type*} (s : Set α) (hs : s.Finite)
    (p : α → ℝ → Prop) (mono : ∀ a x y, x ≤ y → p a x → p a y)
    (bad : ∀ a ∈ s, ∃ ε : ℝ, 0 < ε ∧ ¬ p a ε) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ¬ p a ε := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨x, hx, hax⟩ := bad a (Set.mem_insert _ _)
    obtain ⟨y, hy, hsy⟩ := ih (fun z hz => bad z (Set.mem_insert_of_mem _ hz))
    refine ⟨min x y, lt_min hx hy, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact fun h => hax (mono _ _ _ (min_le_left _ _) h)
    · exact fun h => hsy z hz (mono _ _ _ (min_le_right _ _) h)

theorem centered_of_dense {F : Type} [Field F] [NumberField F]
    (cover : DiscCover F)
    (dense : ∀ c : (F →ₐ[ℚ] ℂ) → ℂ, (∀ σ, c (conjEmbedding σ) = star (c σ)) →
      ∀ ε : ℝ, 0 < ε → ∃ a : F, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a - c σ‖ < ε)
    (finite : ∀ (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (b : F) (R : ℝ),
      {a : F | a - b ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ R}.Finite) :
    CenteredDiscCover F := by
  classical
  intro I hn b c r hc hr hcost
  let R := 1 + ∑ σ, ((2 : ℝ)^r σ + ‖c σ‖)
  let S := {a : F | a - b ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ R}
  let p := fun (a : F) (ε : ℝ) => ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a - c σ‖ ≤ (2 : ℝ)^r σ + ε
  by_contra h
  have bad : ∀ a ∈ S, ∃ ε : ℝ, 0 < ε ∧ ¬ p a ε := by
    intro a ha
    have hbad : ¬ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a - c σ‖ ≤ (2 : ℝ)^r σ :=
      fun hgood => h ⟨a, ha.1, hgood⟩
    obtain ⟨σ, hσ⟩ := not_forall.mp hbad
    refine ⟨(‖σ a - c σ‖ - (2 : ℝ)^r σ) / 2, by linarith, fun hp => ?_⟩
    linarith [hp σ]
  obtain ⟨ε, hε, hgap⟩ := uniform_gap S (finite I b R) p
    (fun _ _ _ hxy hp σ => (hp σ).trans (add_le_add_right hxy _)) bad
  obtain ⟨d, hd⟩ := dense c hc (min ε 1) (lt_min hε one_pos)
  obtain ⟨u, hu, hbound⟩ := cover I hn (b - d) r hr hcost
  have approx (σ : F →ₐ[ℚ] ℂ) :
      ‖σ (u + d) - c σ‖ ≤ (2 : ℝ)^r σ + min ε 1 := by
    rw [map_add, add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add (hbound σ) (hd σ).le)
  refine hgap (u + d) ⟨by rwa [show u + d - b = u - (b - d) by ring], ?_⟩ ?_

  · intro σ
    have hsum : (2 : ℝ)^r σ + ‖c σ‖ ≤ ∑ τ, ((2 : ℝ)^r τ + ‖c τ‖) :=
      Finset.single_le_sum (f := fun τ => (2 : ℝ)^r τ + ‖c τ‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)
    unfold R
    linarith [norm_sub_norm_le (σ (u+d)) (c σ), approx σ, min_le_right ε 1]

  · exact fun σ => (approx σ).trans (add_le_add_right (min_le_left _ _) _)

end Q484.Tensor
