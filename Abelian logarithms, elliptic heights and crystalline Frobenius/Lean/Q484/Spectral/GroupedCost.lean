import Q484.Spectral.Sites

namespace Q484.Spectral
open Real
open scoped Classical

abbrev SiteTensor (s d t : ℕ) := ((i : ChainSites s) → siteBasis s d t i) → ℂ

/-- The bound for the interpolated sum at the output sites, evaluated
on the rounded real array itself. The estimate on each summand must
hold uniformly over systems. -/
theorem groupedCost {s d t : ℕ} {J Ω : Type*} [Fintype J] [Nonempty J] [Nonempty Ω]
    (Z : ChainEntries s d t → ℝ) (hz : Z ≠ 0) (T : J → SiteTensor s d t)
    (decomp : grouped s d t Z = ∑ j, T j)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → J × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (J × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (a M : ℝ) (ha : 0 < a)
    (cost : ∀ ω j, φ ω (T j) ≤ exp (M * log 2 / a)) :
    (⨆ ω, a * (log (φ ω (grouped s d t Z)) / log 2)) ≤
      M + a * (log (Fintype.card J) / log 2) := by
  have hp : ∀ ω, 0 < φ ω (grouped s d t Z) :=
    fun ω => zero_lt_one.trans_le (ordinary_one_le _ (grouped_ne_zero hz)
      _ _ (restrict ω) (unit ω))
  rw [decomp] at hp ⊢
  exact spectral_sup_sum T φ ψ mono add a M ha hp cost

end Q484.Spectral
