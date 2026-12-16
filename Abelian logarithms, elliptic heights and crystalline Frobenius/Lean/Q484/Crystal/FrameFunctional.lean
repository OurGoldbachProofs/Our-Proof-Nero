import Q484.Crystal.Frame
import Q484.Readout.Functional

namespace Q484.Crystal
open MvPolynomial Q484.Readout

/-- One common rational functional for the archimedean and receiving
columns. The degree is exactly twice the chosen degree bound. -/
theorem frame_functional {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (r : ℕ) (hr : p.totalDegree ≤ r) :
    ∃ c : (Fin (2 * r) → Col ι κ) → ℚ, ∀ (K : Type) [Field K] [CharZero K]
      (U B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K), B.det = 1 →
      rationalFunctional K c (pureCoordinates _ (rawFrame U B m)) =
        U.det ^ r * aeval (markedEntries m B) p := by
  classical
  have hh := substitution_homogeneous p r 2 (denominator ℚ) (numerator ℚ)
    hr (denominator_homogeneous ℚ) (numerator_homogeneous ℚ)
  obtain ⟨c, hc⟩ := homogeneous_word_expansion _ hh
  refine ⟨c, ?_⟩
  intro K _ _ U B m hB
  change (∑ w, (c w : K) * ∏ i, rawFrame U B m (w i)) = _
  rw [← hc K (rawFrame U B m), map_sum]
  have hex : aeval (markedEntries m B) p =
      ∑ d ∈ p.support, algebraMap ℚ K (p.coeff d) *
        d.prod (fun i k => (markedEntries m B i) ^ k) := by
    have he : aeval (markedEntries m B) p =
        eval (markedEntries m B) (p.map (algebraMap ℚ K)) := by rw [eval_map]; rfl
    rw [he]
    rw [MvPolynomial.eval_eq, support_map_of_injective p (algebraMap ℚ K).injective]
    simp only [coeff_map, Finsupp.prod]
  rw [hex, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hle : d.sum (fun _ k => k) ≤ r :=
    le_trans (Finset.le_sup (f := fun e : _ →₀ ℕ => e.sum (fun _ k => k)) hd) hr
  simp only [map_mul, map_pow, aeval_C, Finsupp.prod, Finsupp.sum, map_prod,
    frame_num ℚ U B m hB, frame_den, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  unfold Finsupp.sum at hle
  rw [show U.det ^ r = U.det ^ (r - ∑ i ∈ d.support, d i) *
      U.det ^ (∑ i ∈ d.support, d i) by rw [← pow_add, Nat.sub_add_cancel hle]]
  ring

end Q484.Crystal
