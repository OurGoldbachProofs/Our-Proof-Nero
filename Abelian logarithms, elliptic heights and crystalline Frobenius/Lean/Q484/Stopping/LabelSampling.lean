import Q484.Stopping.ConditionedSampling

namespace Q484.Stopping

/-- L1236. Choose a representation separately for each ordered pair. -/
theorem label_sampling {F G κ : Type*} [Group F] [Group G]
    [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    (labels : Finset κ) (z q : ℂ) (t : κ → ℂ)
    (M A B R H : ℝ) (hm' : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : labels.card * B ≤ m * M)
    (hn : ∀ f, ‖x f‖ ≤ R)
    (hu : 2 * Real.exp (-A) ≤ ‖z / q‖)
    (hz : ∀ f a, χ f = χ a → ∃ j : ℤ, ∃ l ∈ labels,
      x f - x a = z * ((j : ℂ) / q + t l))
    (hmin : ∀ f a, χ f = χ a → a ≠ f → Real.exp (-B) ≤ ‖x f - x a‖) :
    ∃ L : Matrix F (G × Fin m) ℂ, L * sampleJets χ x m = 1 ∧
      sampleJets χ x m * L = 1 ∧
      (∀ p f, ‖sampleJets χ x m p f‖ ≤ Real.exp (m * H)) ∧
      ∀ f p, ‖L f p‖ ≤ Real.exp (m * (2 * M + A + H)) := by
  classical
  obtain ⟨_, l₀, _, _⟩ := hz 1 1 rfl
  have hrep : ∀ f a, ∃ j : ℤ, ∃ l : κ, χ f = χ a →
      l ∈ labels ∧ x f - x a = z * ((j : ℂ) / q + t l) := by
    intro f a
    by_cases h : χ f = χ a
    · obtain ⟨j,l,hl,he⟩ := hz f a h
      exact ⟨j,l,fun _ => ⟨hl,he⟩⟩
    · exact ⟨0,l₀,fun he => (h he).elim⟩
  choose j label h using hrep
  refine conditioned_sampling χ x m hm hmul hsep labels label (z / q)
    M A B R H hm' hM hA hB hR hH hr ht hn (fun f a ha => (h f a ha).1) hu ?_ hmin
  intro f a b ha hb he hab
  have h₁ := (h f a ha).2
  have h₂ := (h f b hb).2
  rw [he] at h₁
  have hd : x a - x b = z / q * ((j f b - j f a : ℤ) : ℂ) := by
    rw [Int.cast_sub, show x a - x b = (x f - x b) - (x f - x a) by ring,
      h₁, h₂]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨j f b - j f a, ?_, hd⟩
  intro hzero
  have hpos := hmin a b (ha.symm.trans hb) hab.symm
  rw [hd, hzero, Int.cast_zero, mul_zero, norm_zero] at hpos
  exact (Real.exp_pos _).not_ge hpos

end Q484.Stopping
