import Q484.Stopping.Sampling

namespace Q484.Stopping

/-- L1236. The analytic conditioning estimate before specialization to
the lattice. Labels are measured relative to the frequency in the inverse row.
The distinguished frequency may be given the zero vector as label. -/
theorem conditioned_sampling {F G κ : Type*} [Group F] [Group G]
    [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    (labels : Finset κ) (label : F → F → κ) (u : ℂ)
    (M A B R H : ℝ) (hm' : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : labels.card * B ≤ m * M)
    (hn : ∀ f, ‖x f‖ ≤ R) (hl : ∀ f a, χ f = χ a → label f a ∈ labels)
    (hu : 2 * Real.exp (-A) ≤ ‖u‖)
    (hfreq : ∀ f a b, χ f = χ a → χ f = χ b → label f a = label f b →
      a ≠ b → ∃ d : ℤ, d ≠ 0 ∧ x a - x b = u * d)
    (hmin : ∀ f a, χ f = χ a → a ≠ f → Real.exp (-B) ≤ ‖x f - x a‖) :
    ∃ L : Matrix F (G × Fin m) ℂ, L * sampleJets χ x m = 1 ∧
      sampleJets χ x m * L = 1 ∧
      (∀ p f, ‖sampleJets χ x m p f‖ ≤ Real.exp (m * H)) ∧
      ∀ f p, ‖L f p‖ ≤ Real.exp (m * (2 * M + A + H)) := by
  classical
  have hx : ∀ a b, χ a = χ b → x a = x b → a = b := by
    intro a b hc hab
    by_contra hne
    have h := hmin a b hc (Ne.symm hne)
    rw [hab, sub_self, norm_zero] at h
    exact (Real.exp_pos _).not_ge h
  obtain ⟨L,hL,hL',e,he,heL⟩ := sampleJets_explicit_inverse χ x m hm hmul hsep hx
  refine ⟨L,hL,hL',?_,?_⟩
  · rintro ⟨g,i⟩ f
    exact blocks_forward_entry χ (fun a _ => x a) f g i i H hH
      (finite_character_norm _ _) ((hn f).trans ((le_add_of_nonneg_left zero_le_one).trans hr))
  · rintro f ⟨g,j⟩
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective f
    rw [heL]
    have heq : ∀ a, χ (e (c,i)) = χ (e (c,a)) :=
      fun a => (he c i).trans (he c a).symm
    have hne : ∀ a b, a ≠ b → e (c,a) ≠ e (c,b) :=
      fun a b h h' => h (congrArg Prod.snd (e.injective h'))
    exact blocks_inverse_entry (fun d : Set.range χ => d.val)
      (fun d a => x (e (d,a))) c g i j labels (fun a => label (e (c,i)) (e (c,a)))
      u M A B R H (finite_character_norm _ _) hm' hM hA hB hR hH hr ht
      (fun a => hn _) (fun a => hl _ _ (heq a)) hu
      (fun a b hab h => hfreq _ _ _ (heq a) (heq b) hab (hne a b h))
      (fun a h => hmin _ _ (heq a) (hne a i h))

end Q484.Stopping
