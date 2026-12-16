import Q484.Spectral.PlaneSaving

namespace Q484.Spectral
open Real
noncomputable section

/-- Euclidean distance in Cartesian coordinates (not the product sup metric). -/
def cartesianLength (p q : ℝ × ℝ) : ℝ :=
  sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

def stationPoint (η x : ℝ) : ℝ × ℝ := (x, 2 * η * x)

/-- The two- and three-site instances of the half-perimeter input in
Appendix B.2. The degenerate polygon traverses its segment twice. -/
theorem halfPerimeter_values (Δ : Set (ℝ × ℝ) → ℝ)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (η x : ℝ) :
    Δ {(0,0),(1,0)} = 1 ∧
    Δ {(0,0),(1,0),stationPoint η x} = idealStation η x := by
  constructor
  · rw [pair]
    norm_num [cartesianLength]
  · rw [triple]
    norm_num [cartesianLength, stationPoint, idealStation]

/-- Translate the shared-index value Δ log₂(q) to multiplicative
coordinates at the same spectral point and scale a. -/
theorem halfPerimeter_edges {s d t : ℕ} (a : ℝ) (ha : 0 < a)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (x : ℕ → ℝ) (U : ℝ) (Δ : Set (ℝ × ℝ) → ℝ)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (hbit : ∀ k i, 0 < bit k i sharedBit ∧
      a * (log (bit k i sharedBit) / log 2) =
        Δ {(0,0),(1,0),stationPoint (U^20)⁻¹ (x (i.val+1))})
    (hdata : ∀ k, 0 < data k (sharedData d) ∧
      a * (log (data k (sharedData d)) / log 2) =
        Δ {(0,0),(1,0)} * (log d / log 2)) :
    (∀ k i, bit k i sharedBit =
      exp (idealStation (U^20)⁻¹ (x (i.val+1)) * log 2 / a)) ∧
    (∀ k, data k (sharedData d) = exp ((log d / log 2) * log 2 / a)) := by
  have convertValue (y v : ℝ) (hy : 0 < y) (h : a * (log y / log 2) = v) :
      y = exp (v * log 2 / a) := by
    have h2 : 0 < log 2 := Real.log_pos (by norm_num)
    rw [← h, show a * (log y / log 2) * log 2 / a = log y by field_simp,
      Real.exp_log hy]
  constructor
  · intro k i
    exact convertValue _ _ (hbit k i).1 ((hbit k i).2.trans
      (halfPerimeter_values Δ pair triple _ _).2)
  · intro k
    apply convertValue _ _ (hdata k).1
    rw [(hdata k).2, (halfPerimeter_values Δ pair triple 0 0).1, one_mul]

end
end Q484.Spectral
