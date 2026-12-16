import Q484.Compression.GlobalTangent

namespace Q484.Compression
open Q484.Readout
open scoped Classical

theorem global_tangent_radius {σ : Type} [Fintype σ] [DecidableEq σ] {n N d : ℕ}
    (full : Finset σ) (q : Fin n → ℕ) (a : Fin n) (u : ↥full → Fin n → ℂ)
    (M : ℕ) (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hu : ∀ j i, ‖u j i‖ ≤ B) (j : ↥full) (x : Fin n → ℤ)
    (hx : x ∈ gridFrequencySet N d q a) :
    ‖gridLabelB full u j x‖ + E * ∑ i, ‖(x i : ℂ)‖ ≤ (B + E) * (n * (M : ℝ)) := by
  have hz (i : Fin n) : ‖(x i : ℂ)‖ ≤ (M : ℝ) := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    have h := (distinctFrequency_bound N q a y i).le.trans (hw i)
    simpa only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
      (show (((distinctFrequency N q a y i).natAbs : ℕ) : ℝ) ≤ M by exact_mod_cast h)
  have hsum : (∑ i, ‖(x i : ℂ)‖) ≤ n * (M : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz i)
  have hpair : ‖gridLabelB full u j x‖ ≤ B * ∑ i, ‖(x i : ℂ)‖ := by
    change ‖∑ i, (x i : ℂ) * u j i‖ ≤ _
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hu j i) (norm_nonneg _)
  refine (add_le_add hpair le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left hsum (add_nonneg hB hE)

end Q484.Compression

