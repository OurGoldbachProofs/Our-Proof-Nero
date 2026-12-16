import Q484.Spectral.EnvelopeUpper
import Q484.Spectral.ExactComparisonGrid
import Q484.Tensor.ProductComparison

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

def gridSamples {ι : Type} [Fintype ι] (Y : ι → ℝ) (P : (ι → ℝ) → ℝ)
    (diam L : ℝ) : Prop :=
  ∀ (Z G : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
    (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
    (∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) →
    let α := log (1 + 3 * (frob (Y - Z - G) / frob Y)) / log 2
    let β := (b : ℝ) / (b + (q : ℝ))
    let χ := diam * (log (Fintype.card ι) / log 2)
    P Z < P Y → α + β ≤ 2/3 →
    ∀ η : ℝ, 0 < η → ∃ W : ℝ, 0 ≤ W ∧ ∀ l u : ℝ, α < l → β < u →
      l+u < 1 → Nonempty (PlanarGridData (P Y+3*W) (P Z+3*W+η)
        (P Y+χ-P Z) (L+η) l u)

variable {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}

def productGridSamples (G : Γ → WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
      (ap : 0 < Δ (Set.range p))
      (D : S → Type) [∀ i, Fintype (D i)] (J : Type) [Fintype J]
      (support : J → Set S) (_ : ∀ j, (support j).Nonempty)
      (A : J → Type) [∀ j, Fintype (A j)] (_ : ∀ j, 0 < Fintype.card (A j))
      (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)),
      gridSamples (fun x : ∀ i, D i =>
        if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
        then 1 else 0) (ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap)
          (Δ (Set.range p)) D) (siteDiameter p) (Δ (Set.range p))

theorem productComparisonOfGrid (G : Γ → WholePlane Δ)
    (metric : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ)
      (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) (γ : Γ),
      wireMetric ((G γ).atSites S p hp ap) p (Δ (Set.range p)))
    (samples : productGridSamples G) :
    Q484.Tensor.productComparison G := by
  intro S _ p hp ap D _ J _ support hs A _ ha read
  letI : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.mp (ha j)
  letI : ∀ i, Nonempty (D i) := fun i =>
    ⟨(read i).symm (fun j _ => Classical.arbitrary (A j))⟩
  let K := fun γ => (G γ).atSites S p hp ap
  obtain ⟨o⟩ := (K (Classical.arbitrary Γ)).nonempty
  have hd : 0 ≤ siteDiameter p :=
    (show 0 ≤ cartesianLength (p o) (p o) from sqrt_nonneg _).trans
      (length_le_siteDiameter p o o)
  have hc : (1 : ℝ) ≤ Fintype.card (∀ i, D i) := by
    exact_mod_cast (show 1 ≤ Fintype.card (∀ i, D i) from Fintype.card_pos)
  exact exactComparisonOfPlanarGrid _ (ordinaryEnvelope K _ D) (siteDiameter p) _
    ap.le (mul_nonneg hd (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num))))
    (ordinaryEnvelope_nonneg K _ ap.le D)
    (ordinaryEnvelope_upper K p _ ap.le (metric S p hp ap) D _)
    (samples S p hp ap D J support hs A ha read)

end
end Q484.Spectral

