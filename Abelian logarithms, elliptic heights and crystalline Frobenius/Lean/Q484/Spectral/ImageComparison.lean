import Q484.Spectral.PlaneImage
import Q484.Spectral.CompareEnvelope
import Q484.Spectral.SharedHypergraph

namespace Q484.Spectral
open Real
open scoped Classical

/-- The full difference, before using nonnegativity of the second term. -/
def exactComparison {ι : Type*} [Fintype ι] (Y : ι → ℝ)
    (P : (ι → ℝ) → ℝ) (diam a : ℝ) : Prop :=
  ∀ (Z W : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
    (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
    (∀ i, ∃ n : ℤ, W i = 2 ^ q * (n : ℝ)) →
    let ρ := log (1 + 3 * (frob (Y - Z - W) / frob Y)) / log 2 +
      (b : ℝ) / (b + (q : ℝ))
    ρ < 1 → (1 - ρ) * (P Y - P Z) ≤
      ρ * (diam * (log (Fintype.card ι) / log 2)) + a * (log 3 / log 2)

theorem imageComparison {s d t : ℕ} {Γ : Type*}
    (G : Γ → OrdinarySystem (ChainSites s)) (diam a : ℝ) (hdiam : diam ≤ a)
    (atg : ∀ Y : ChainEntries s d t → ℝ,
      (∀ x, (Y x : ℂ) =
        sharedLabelProduct (fun i => incidentEquiv s d t i (groupLegs s d t x i))) →
      exactComparison Y (planeValue (fun γ => (G γ).value (siteBasis s d t)) a) diam a) :
    exactComparison (identityPower s d t)
      (planeValue (systemValue (imageSystem G d t) d t) a) a a := by
  have hp : planeValue (systemValue (imageSystem G d t) d t) a =
      planeValue (fun γ => (G γ).value (siteBasis s d t)) a :=
    funext (planeImage_eq G a)
  rw [hp]
  exact compareEnvelope _ _ _ diam a le_rfl (fun _ _ => le_rfl) hdiam
    (atg _ (fun x => identityPower_sharedLabelProduct x))

end Q484.Spectral
