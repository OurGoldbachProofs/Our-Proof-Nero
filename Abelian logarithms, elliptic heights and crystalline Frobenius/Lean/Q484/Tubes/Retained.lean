import Q484.Tubes.Rows
import Q484.Tubes.Inverse

namespace Q484.Tubes

lemma retained_inverses {G R : Type*} [Fintype G] [CommRing R] {d N : ℕ}
    (e : G ≃ (Fin d → Fin N))
    (f g : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a η : ℝ) (hη : 0 < η)
    {i : G} (hi : i ∉ polarRows e f b a η) (hj : i ∉ polarRows e g b a η)
    (y : Fin d → ℝ) (t : ℝ) (ht : |a-t| ≤ η)
    (hy : dist (fun k => (e i k).val / (N : ℝ)) y ≤ η)
    (φ : R →+* ℂ) (δ : R) (h : ℂ) (k : ℕ) (hh : ‖h‖ ≤ 1)
    (hf : f (y + t • b) = ‖h‖ / 4)
    (hg : g (y + t • b) = ‖φ δ * h^k‖ / 4) :
    (h ≠ 0 ∧ ‖h⁻¹‖ ≤ (4 * η)⁻¹) ∧ (φ δ ≠ 0 ∧ ‖(φ δ)⁻¹‖ ≤ (4 * η)⁻¹) := by
  have h₁ := retained e f b a η hi y t ht hy
  have h₂ := retained e g b a η hj y t ht hy
  rw [hf] at h₁
  rw [hg] at h₂
  exact ⟨standard_inverse h hη (by linarith only [h₁]),
    homogenized_inverse φ δ h k hη hh (by linarith only [h₂])⟩

end Q484.Tubes
