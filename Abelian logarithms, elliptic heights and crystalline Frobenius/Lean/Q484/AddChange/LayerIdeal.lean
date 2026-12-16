import Q484.AddChange.LayerCoeff
import Q484.Smooth.Ideal

namespace Q484.AddChange
open Q484.Mixed Q484.Smooth NumberField

theorem layerIdeal {L : Type} [Field L] [NumberField L] {n : ℕ}
    (B : (Fin n → ℕ) → L) (I : Ideal (𝓞 L)) (J N : ℕ) (hN : 0 < N)
    (hb : ∀ k, (∑ i, k i) ≤ J → IdealClears I (B k))
    (j h : ℕ) (e : Fin n →₀ ℕ) (hh : h ≤ J) :
    IdealClears (I * Ideal.span {(N : 𝓞 L)} ^ J)
      ((layerPolynomial B ((j : L) / N) h).coeff e) := by
  rcases layerCoeff B ((j : L) / N) h e with hz | ⟨m, hm, he⟩
  · rw [hz]
    exact fun _ _ => ⟨0, by rw [mul_zero, map_zero]⟩
  rw [he]
  refine (hb m (hm.le.trans hh)).mul ?_
  have hu : IdealClears (Ideal.span {(N : 𝓞 L)}) ((j : L) / N) := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨b * j, ?_⟩
    rw [map_mul, map_mul, map_natCast, map_natCast, mul_comm (N : L), mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hp := idealClearsFinProduct (fun _ : Fin h => (j : L) / N) (fun _ => hu)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  exact hp.restrict (Ideal.pow_le_pow_right hh)

end Q484.AddChange
