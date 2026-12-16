import Q473Plus.Volume.FiniteCenters

namespace Q473Plus.Volume

/-- A regular factor at just one boundary coordinate through the
centre suffices for all m extra zeros. Its finiteness follows from
the weak signs on the refined cone. -/
theorem finite_center_regular {G V κ S : Type} [Group G]
    [AddCommGroup V] [Module ℚ V] [CommRing S]
    {r d : ℕ} (w : Fin r → Fin d → ℕ) (a : Fin d)
    (nonzero : ∃ i, 0 < w i a)
    (v : Fin r → V) (forms : κ → V →ₗ[ℚ] ℚ)
    (hsign : ∀ k, (∀ i, 0 ≤ forms k (v i)) ∨ (∀ i, forms k (v i) ≤ 0))
    (hz : ∀ k, forms k (∑ i, (w i a : ℚ) • v i) = 0)
    (T : Fin r → G) (b : ℕ) (hb : 0 < b)
    (log_zero : ∀ i, (∀ k, forms k (v i) = 0) → T i ^ b = 1)
    (z : Fin d → S) (u : Fin r → S) (m : ℕ) (residual : S)
    (source : ∀ i, IsOfFinOrder (T i) →
      Cartier.toricCoordinates w z u i ^ m ∣ residual) :
    z a ^ m ∣ residual := by
  obtain ⟨i, hi⟩ := nonzero
  have hfin := finite_center_generators w a v forms hsign hz T b hb log_zero i
    ((Cartier.X_mem_toricCenter_iff w a i).mpr hi)
  apply dvd_trans _ (source i hfin)
  apply pow_dvd_pow_of_dvd
  rw [Cartier.toric_factor w z u a i]
  exact (dvd_pow_self _ hi.ne').trans (dvd_mul_left _ _)

end Q473Plus.Volume
