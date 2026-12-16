import Q484.Spectral.SpectrumBounded
import Q484.Spectral.ATG

namespace Q484.Spectral
open Real
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem planeValue_nonneg {s d t : ℕ} {Ω : Type*} [Nonempty Ω]
    (φ : Ω → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (u : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      u ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → u ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 < a) (Z : ChainEntries s d t → ℝ) (hz : Z ≠ 0) :
    0 ≤ planeValue φ a Z := by
  have h := grouped_ne_zero hz
  by_cases b : BddAbove (Set.range fun ω => a * (log (φ ω (grouped s d t Z)) / log 2))
  · exact supremum_nonneg (S := ChainSites s) (d := siteBasis s d t) _ h φ u restrict unit a ha.le b
  · unfold planeValue
    exact le_of_eq (Real.sSup_of_not_bddAbove b).symm

set_option maxHeartbeats 1200000 in
theorem planeComparison {s d t : ℕ} {Ω : Type*} [Nonempty Ω]
    (φ : Ω → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (u : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      u ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → u ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 < a) (Y : ChainEntries s d t → ℝ) (delta : ℝ)
    (atg : ∀ (Z G : (ChainEntries s d t) → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) →
      let ρ := Real.log (1 + 3 * (frob (Y - Z - G) / frob Y)) / Real.log 2 +
        (b : ℝ) / (b + (q : ℝ))
      ρ < 1 → (1 - ρ) * (planeValue φ a Y - planeValue φ a Z) ≤
        ρ * (a * (Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2)) +
          delta * (Real.log 3 / Real.log 2)) :
    twoErrorAt Y (planeValue φ a) a delta :=
  twoErrorAt_of_ATG Y _ a delta
    (planeValue_nonneg φ u restrict unit a ha) atg

end Q484.Spectral




