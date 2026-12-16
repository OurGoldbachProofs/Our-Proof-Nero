import Q484.Smooth.PathBound
import Q484.Smooth.IdealNorm

namespace Q484.Smooth

open scoped NumberField

/-- One denominator for the entire family of unpowered samples, independent
of the sample and the two matrix indices. The archimedean estimate concerns
the same matrices at every embedding. -/
theorem sampleFamilySize {K I J α W : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] (den : α → Ideal (𝓞 K)) (s : Finset α)
    (L : W → List (Matrix I I K)) (D : W → Matrix I J K)
    (n : ℕ) (B : ℝ) (hne : ∀ a ∈ s, den a ≠ ⊥)
    (hlen : ∀ w, (L w).length + 1 ≤ n)
    (hd : ∀ w i j, ∃ r ∈ s, IdealClears (den r) (D w i j))
    (hl : ∀ w, ∀ A ∈ L w, ∀ i j, ∃ r ∈ s, IdealClears (den r) (A i j))
    (hd' : ∀ σ : K →+* ℂ, ∀ w i j, ‖σ (D w i j)‖ ≤ B)
    (hl' : ∀ σ : K →+* ℂ, ∀ w, ∀ A ∈ L w, ∀ i j, ‖σ (A i j)‖ ≤ B) :
    ∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧
      normalizedLogNorm E = (n : ℝ) * ∑ a ∈ s, normalizedLogNorm (den a) ∧
      (∀ w i j, IdealClears E (((L w).prod * D w) i j)) ∧
      ∀ σ : K →+* ℂ, ∀ w i j, ‖σ (((L w).prod * D w) i j)‖ ≤
        (Fintype.card I : ℝ) ^ (L w).length * B ^ ((L w).length + 1) := by
  refine ⟨(∏ a ∈ s, den a) ^ n, ?_, normalizedLogNorm_prod_pow den s n hne,
    fun w i j => pathEntry_clear den s (D w) j (L w) i n (hlen w)
      (fun a => hd w a j) (hl w), ?_⟩
  · change (∏ a ∈ s, den a) ^ n ≠ 0
    exact pow_ne_zero n (Finset.prod_ne_zero_iff.mpr hne)
  intro σ w i j
  rw [Q484.Tensor.pathExpansion, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin (L w).length → I, B ^ ((L w).length + 1) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [map_prod, norm_prod]
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (f := fun t => ‖σ (Q484.Tensor.pathFactor (D w) j (L w) i p t)‖)
        (g := fun _ => B) (fun t _ => norm_nonneg _)
        (fun t _ => pathFactor_property (D w) j (L w) i p t
          (fun x => ‖σ x‖ ≤ B) (fun a => hd' σ w a j) (hl' σ w)))
    _ = _ := by simp

end Q484.Smooth
