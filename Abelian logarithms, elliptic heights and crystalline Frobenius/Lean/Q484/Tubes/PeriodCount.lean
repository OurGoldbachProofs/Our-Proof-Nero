import Q484.Tubes.Period
import Q484.Tubes.Rows

namespace Q484.Tubes
open MeasureTheory

/-- Section 3.1. Uniform bound for the actual deleted rows in real
period labels, from a local metric Weierstrass factorization at zeros.
No volume, atlas, grid packing or counting hypothesis is used. -/
theorem period_polar_count {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (b : Fin d → ℝ) (B L A : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (localPrep : ∀ y ∈ Set.Icc (fun _ : Fin d => -B) (fun _ => 1+B),
      ∃ (e : (Fin d → ℝ) ≃L[ℝ] X × ℂ) (T : Set (X × ℂ)),
      IsCompact T ∧ e y ∈ interior T ∧
      ((ContinuousOn (f ∘ e.symm) T ∧ ∀ z ∈ T, 0 < f (e.symm z)) ∨
        ∃ (frame : X × ℂ → ℝ) (unit : X × ℂ → ℂ) (u : ℕ),
        ContinuousOn frame T ∧ ContinuousOn unit T ∧
        (∀ z ∈ T, 0 < frame z) ∧ (∀ z ∈ T, unit z ≠ 0) ∧ 0 < u ∧
        ∀ x : X, ∃ r : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ T →
          f (e.symm (x,z)) = frame (x,z) * ‖unit (x,z) * ∏ i, (z - r i)‖)) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (G : Type) [Fintype G] (e : G ≃ (Fin d → Fin N)),
      (polarRows e f b a η).card ≤ ⌊K * (R ^ A)⁻¹ * (N : ℝ)^d⌋₊ := by
  apply polarRows_card (X := X) f b B L A hb hB hL hA hlip
  intro y hy
  obtain ⟨e,T,hc,hi,h⟩ := localPrep y hy
  exact period_box ν f hf y e T hc hi h

end Q484.Tubes
