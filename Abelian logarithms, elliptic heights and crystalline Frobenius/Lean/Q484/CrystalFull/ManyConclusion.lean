import Q484.CrystalFull.ManyIdeal

namespace Q484.CrystalFull
open MvPolynomial Q484.Crystal Q484.JointCrystal

variable {σ : Type} [DecidableEq σ]

/-- One elementary action at one place suffices at each step. -/
theorem many_word (W : Set (σ → Frame ℂ))
    (upper : ∀ A ∈ W, ∀ i : σ, ∀ t : ℂ,
      Function.update A i (A i * upperShear t) ∈ W)
    (lower : ∀ A ∈ W, ∀ i : σ, ∀ t : ℂ,
      Function.update A i (A i * lowerShear t) ∈ W)
    (A : σ → Frame ℂ) (ha : A ∈ W) (i : σ) (z : Fin 5 → ℂ) :
    Function.update A i (A i * fiveShears z) ∈ W := by
  have h₁ := upper A ha i (z 0)
  have h₂ := lower _ h₁ i (z 1)
  have h₃ := upper _ h₂ i (z 2)
  have h₄ := lower _ h₃ i (z 3)
  have h₅ := upper _ h₄ i (z 4)
  have overwrite (U : σ → Frame ℂ) (x y : Frame ℂ) :
      Function.update (Function.update U i x) i y = Function.update U i y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Function.update_of_ne]
  simpa only [Function.update_self, overwrite, fiveShears, mul_assoc] using h₅

/-- Algebraic part of Corollary 7.4, after obtaining the stopped set for
each rational relation. The output allows any algebraic coefficient field. -/
theorem many_kernel_of_stopping [Fintype σ]
    {K : Type} [Field K] [CharZero K]
    (L : Type) [Field L] [CharZero L] [Algebra L K]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (B : σ → Frame K) (hB : ∀ i, (B i).det = 1)
    (stop : ∀ p : MvPolynomial (Empty ⊕ (σ × (Fin 2 × Fin 2))) ℚ,
      aeval (manyEntries Empty.elim B) p = 0 →
      ∃ (F : Frame ℂ) (h : ℕ) (W : Set (σ → Frame ℂ)),
        F.det ≠ 0 ∧ (fun _ => F) ∈ W ∧
        (∀ A ∈ W, ∀ i : σ, ∀ t : ℂ, Function.update A i (A i * upperShear t) ∈ W) ∧
        (∀ A ∈ W, ∀ i : σ, ∀ t : ℂ, Function.update A i (A i * lowerShear t) ∈ W) ∧
        ∀ A ∈ W, F.det ^ h *
          aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p = 0)
    (p : MvPolynomial (Slots σ) L) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := σ) L)) := by
  apply many_kernel hB
  apply many_standard
  apply many_free_of_stopping L B
  intro q hq
  obtain ⟨F,h,W,hF,hI,hu,hl,hz⟩ := stop q hq
  exact ⟨F,h,W,hF,hI,many_word W hu hl,hz⟩

end Q484.CrystalFull

