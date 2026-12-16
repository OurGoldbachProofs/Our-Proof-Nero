import Q484.Stopping.Minor

namespace Q484.JointCrystal
open Q484.Stopping

theorem primes_avoiding_minor (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (z : ℤ) (hz : z ≠ 0) (B T : ℕ) (hb : z.natAbs ≤ 2^B)
    (hs : B + T < S.card) :
    ∃ U ⊆ S, T < U.card ∧ ∀ p ∈ U, Nat.Prime p ∧ (z : ZMod p) ≠ 0 := by
  let bad := S.filter (fun p => p ∣ z.natAbs)
  have sub : bad ⊆ S := Finset.filter_subset _ _
  have count : bad.card ≤ B := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (stopping_prime_product z hz bad (fun p h => hp p (sub h))
      (fun _ h => (Finset.mem_filter.mp h).2)).trans hb
  refine ⟨S \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset sub]
    omega
  intro p h
  obtain ⟨hS, hn⟩ := Finset.mem_sdiff.mp h
  refine ⟨hp p hS, fun h0 => hn (Finset.mem_filter.mpr ⟨hS, ?_⟩)⟩
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)

theorem minor_binary_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (b c : ℕ) (hn : n ≤ 2^c) (h : ∀ i j, (A i j).natAbs ≤ 2^b) :
    A.det.natAbs ≤ 2^((c+b)*n) := by
  apply (stopping_minor_size A _ h).trans
  rw [pow_mul, pow_add, mul_pow]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n))

theorem primes_preserving_minor {n : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (A : Matrix (Fin n) (Fin n) ℤ) (hz : A.det ≠ 0)
    (b c T : ℕ) (hn : n ≤ 2^c) (h : ∀ i j, (A i j).natAbs ≤ 2^b)
    (hs : (c+b)*n + T < S.card) :
    ∃ U ⊆ S, T < U.card ∧ ∀ p ∈ U, Nat.Prime p ∧
      ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0 := by
  obtain ⟨U, hu, ht, hg⟩ := primes_avoiding_minor S hp A.det hz _ T
    (minor_binary_size A b c hn h) hs
  refine ⟨U, hu, ht, fun p hU => ⟨(hg p hU).1, ?_⟩⟩
  rw [← RingHom.map_det]
  exact (hg p hU).2

end Q484.JointCrystal
