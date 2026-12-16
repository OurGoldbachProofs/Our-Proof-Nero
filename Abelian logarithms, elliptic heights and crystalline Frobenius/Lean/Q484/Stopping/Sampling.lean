import Q484.Stopping.Blocks
import Q484.Stopping.Enumeration
import Q484.Stopping.Rectangular

namespace Q484.Stopping

variable {F G : Type*} [Group F] [Group G] [Fintype F] [Fintype G]

/-- The sampling matrix with the original frequency indexing. -/
noncomputable def sampleJets (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ) :
    Matrix (G × Fin m) F ℂ :=
  Matrix.of fun p f => (χ f p.1 : ℂ) * (x f ^ p.2.val / (p.2.val.factorial : ℂ))

/-- Character separation gives equal fibres. Distinct nodes are required
only for frequencies with identical restrictions to the sampling subgroup. -/
theorem sampleJets_explicit_inverse [DecidableEq F] [DecidableEq G]
    (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    (hx : ∀ a b, χ a = χ b → x a = x b → a = b) :
    ∃ B : Matrix F (G × Fin m) ℂ,
      B * sampleJets χ x m = 1 ∧ sampleJets χ x m * B = 1 ∧
      ∃ e : (Set.range χ × Fin m) ≃ F, (∀ c i, χ (e (c,i)) = c.val) ∧
        ∀ c i p, B (e (c,i)) p =
          fourierJetInv (fun d : Set.range χ => d.val)
            (fun d => jetBlockInverse (fun j => x (e (d,j)))) (c,i) p := by
  classical
  obtain ⟨e, he⟩ := enumerate_fibres χ m hm hmul hsep
  let y : Set.range χ → Fin m → ℂ := fun c i => x (e (c,i))
  have hy : ∀ c, Function.Injective (y c) := by
    intro c i j hij
    have heq := hx (e (c,i)) (e (c,j)) ((he c i).trans (he c j).symm) hij
    exact congrArg Prod.snd (e.injective heq)
  let ψ : Set.range χ → G →* ℂˣ := Subtype.val
  let L := fourierJetInv ψ (fun c => jetBlockInverse (y c))
  let J := fourierJet ψ (fun c => jetBlock (y c))
  have hL : L * J = 1 := blocks_left_inverse ψ y Subtype.val_injective hy
  have hJ : ∀ p z, sampleJets χ x m p (e z) = J p z := by
    rintro p ⟨c,i⟩
    simp only [sampleJets, Matrix.of_apply, he, J, fourierJet, jetBlock, ψ, y]
  let B : Matrix F (G × Fin m) ℂ := Matrix.of fun f p => L (e.symm f) p
  have hB : B * sampleJets χ x m = 1 := by
    ext f f'
    obtain ⟨z, rfl⟩ := e.surjective f
    obtain ⟨w, rfl⟩ := e.surjective f'
    have h := congrArg (fun A => A z w) hL
    simpa only [Matrix.mul_apply, Matrix.one_apply, B, Matrix.of_apply,
      Equiv.symm_apply_apply, hJ, e.injective.eq_iff] using h
  have hc : Fintype.card (G × Fin m) = Fintype.card F := by
    rw [Fintype.card_prod, Fintype.card_fin, hm, mul_comm]
  refine ⟨B, hB, rectangular_rightInverse (Fintype.equivOfCardEq hc) _ _ hB,
    e, he, ?_⟩
  intro c i p
  simp only [B, Matrix.of_apply, Equiv.symm_apply_apply, L, ψ, y]

theorem sampleJets_invertible [DecidableEq F] [DecidableEq G]
    (χ : F → G →* ℂˣ) (x : F → ℂ) (m : ℕ)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    (hx : ∀ a b, χ a = χ b → x a = x b → a = b) :
    ∃ B : Matrix F (G × Fin m) ℂ,
      B * sampleJets χ x m = 1 ∧ sampleJets χ x m * B = 1 := by
  obtain ⟨B, hb, hb', _⟩ := sampleJets_explicit_inverse χ x m hm hmul hsep hx
  exact ⟨B, hb, hb'⟩

end Q484.Stopping
