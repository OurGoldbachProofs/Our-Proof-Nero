import Q484.Spectral.DirectSum

namespace Q484.Spectral

open scoped Classical

variable {S : Type*} [Fintype S] {d : S → Type*} [∀ i, Fintype (d i)]

noncomputable def selectEntry (x : ∀ i, d i) (i : S) : Matrix Unit (d i) ℂ :=
  fun _ y => if x i = y then 1 else 0

theorem selectEntry_apply (T : (∀ i, d i) → ℂ) (x : ∀ i, d i) :
    contractSites (selectEntry x) T = fun _ => T x := by
  funext u
  unfold contractSites
  rw [Finset.sum_eq_single x]
  · simp [selectEntry]
  · intro y _ hy
    have hn : ¬ ∀ i, x i = y i := fun h => hy (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [selectEntry, hi]), zero_mul]
  · simp

/-- Restriction to a nonzero entry yields a simple tensor with all
dimensions one. The two hypotheses are ATG 1.1 restriction monotonicity
and normalization of nonzero simple tensors. -/
theorem ordinary_one_le (T : (∀ i, d i) → ℂ) (ht : T ≠ 0)
    (φ : ((∀ i, d i) → ℂ) → ℝ) (ψ : ((S → Unit) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix Unit (d i) ℂ) V, ψ (contractSites A V) ≤ φ V)
    (unit : ∀ c : ℂ, c ≠ 0 → ψ (fun _ => c) = 1) : 1 ≤ φ T := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ht
  have h := mono (selectEntry x) T
  rw [selectEntry_apply, unit _ hx] at h
  exact h

theorem supremum_nonneg {Ω : Type*} [Nonempty Ω]
    (T : (∀ i, d i) → ℂ) (ht : T ≠ 0)
    (φ : Ω → ((∀ i, d i) → ℂ) → ℝ) (ψ : Ω → ((S → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix Unit (d i) ℂ) V,
      ψ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → ψ ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 ≤ a)
    (bounded : BddAbove (Set.range fun ω => a * (Real.log (φ ω T) / Real.log 2))) :
    0 ≤ ⨆ ω, a * (Real.log (φ ω T) / Real.log 2) := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  refine le_trans ?_ (le_ciSup bounded ω)
  exact mul_nonneg ha (div_nonneg (Real.log_nonneg
    (ordinary_one_le T ht _ _ (mono ω) (unit ω))) (Real.log_pos (by norm_num)).le)

end Q484.Spectral
