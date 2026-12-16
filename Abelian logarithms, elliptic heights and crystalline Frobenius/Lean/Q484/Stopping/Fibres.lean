import Q484.Stopping.Fourier

namespace Q484.Stopping

variable {F G : Type*} [Group F] [Group G] [Fintype F] [Fintype G]

/- Lines 277–282, 1236. The restrictions separate points of G. The
frequency group can have a nontrivial kernel on restriction. -/
theorem fourierFibre_card (χ : F → G →* ℂˣ)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    {m : ℕ} (hcard : Fintype.card F = m * Fintype.card G) (f₀ : F) :
    Nat.card {f : F // χ f = χ f₀} = m := by
  classical
  let dual (g : G) : F →* ℂˣ :=
    { toFun := fun f => χ f g
      map_one' := by
        have h := hmul 1 1 g
        rw [one_mul] at h
        exact mul_left_cancel (show χ 1 g * χ 1 g = χ 1 g * 1 by rw [mul_one]; exact h.symm)
      map_mul' := fun a b => hmul a b g }
  have hs (g : G) (hg : g ≠ 1) : ∑ f : F, (χ f g : ℂ) = 0 := by
    have hn : (1 : F →* ℂˣ) ≠ dual g := by
      obtain ⟨f, hf⟩ := hsep g hg
      intro he
      exact hf (DFunLike.congr_fun he.symm f)
    simpa [dual] using fourierJet_orthogonality 1 (dual g) hn
  have hc : (Nat.card {f : F // χ f = χ f₀} : ℂ) * (Fintype.card G : ℂ) =
      (Fintype.card F : ℂ) := by
    calc
      _ = ∑ f : F, if χ f = χ f₀ then (Fintype.card G : ℂ) else 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
        simp
      _ = ∑ f : F, ∑ g : G, (χ f₀ g : ℂ)⁻¹ * (χ f g : ℂ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases he : χ f = χ f₀
        · simp [he]
        · rw [ite_eq_right he, fourierJet_orthogonality _ _ (Ne.symm he)]
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ (1 : G))]
        · simp
        · intro g _ hg
          rw [← Finset.mul_sum, hs g hg, mul_zero]
  have hnat : Nat.card {f : F // χ f = χ f₀} * Fintype.card G = Fintype.card F := by
    exact_mod_cast hc
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hnat.trans hcard)

end Q484.Stopping
