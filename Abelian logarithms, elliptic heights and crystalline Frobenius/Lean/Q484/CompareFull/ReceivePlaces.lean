import Q484.Division.MarkedAbove
import Q484.Division.ReceiveFW
import Q484.Tensor.FinitePlaces

namespace Q484.CompareFull
open NumberField Module IsDedekindDomain Q484.Division

theorem receivePlaces {L : Type} [Field L] [NumberField L]
    (K : Type) [Field K] [NumberField K] [Algebra L K]
    (p : ℕ) [hp : Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [hv : v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    let places := primesOverFinset v₀ (𝓞 K)
    places.Nonempty ∧ (∀ v ∈ places, v.IsMaximal) ∧ (∀ v ∈ places, v ≠ ⊥) ∧
    (∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)})) ∧
    1 / (finrank ℚ L : ℝ) ≤ ∑ v ∈ places,
      (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ K : ℝ) := by
  intro places
  have hv₀ : v₀ ≠ ⊥ := NeZero.ne v₀
  refine ⟨placesAbove_nonempty (F := K) hv₀, receive_places_maximal K v₀,
    receive_places_ne_bot K v₀, fun v h => placeAbove_liesOver_int (F := K) hv₀ ⟨v,h⟩ hv, ?_⟩
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := intPrime_isMaximal hp.out
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.out.ne_zero]
  have he : 1 ≤ (Ideal.span {(p : ℤ)}).ramificationIdx' v₀ *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v₀ := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ v₀ hn, Ideal.inertiaDeg'_eq_inertiaDeg _ v₀]
    exact Nat.mul_pos (v₀.ramificationIdx_pos ℤ) (v₀.inertiaDeg_pos ℤ)
  unfold places
  rw [Q484.Tensor.finite_ef_weight K (Ideal.span {(p : ℤ)}) v₀ hv₀]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _)

#print axioms receivePlaces
end Q484.CompareFull
