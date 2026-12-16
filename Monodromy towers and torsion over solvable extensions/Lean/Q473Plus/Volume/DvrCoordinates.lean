import Q473Plus.Volume.Toric
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

namespace Q473Plus.Volume.Cartier

theorem dvr_toric_coordinates {S : Type} [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsNoetherianRing S] {d : ℕ} (z y : Fin d → S) (j : Fin d)
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (hy : ∀ i, y i ≠ 0) :
    ∃ (w : Fin d → Fin d → ℕ) (u : Fin d → Sˣ),
      y = toricCoordinates w z (fun i => ↑(u i)) := by
  have h (i : Fin d) : ∃ (n : ℕ) (u : Sˣ), y i = ↑u * z j ^ n := by
    have hp : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨z j, parameter⟩
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal S hp
      (Ideal.span {y i}) (mt Ideal.span_singleton_eq_bot.mp (hy i))
    rw [parameter, Ideal.span_singleton_pow] at hn
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hn).symm
    exact ⟨n, u, by rw [mul_comm]; exact hu.symm⟩
  choose n u hu using h
  refine ⟨fun i k => if k = j then n i else 0, u, ?_⟩
  funext i
  rw [toricCoordinates, Finset.prod_eq_single j]
  · simpa using hu i
  · intro k _ h
    simp [h]
  · simp

end Q473Plus.Volume.Cartier
