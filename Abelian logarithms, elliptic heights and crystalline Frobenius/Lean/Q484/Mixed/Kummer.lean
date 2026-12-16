import Q484.Criterion.Kummer

namespace Q484.Mixed

variable {A : Type*} [AddCommGroup A] {N ℓ c : ℕ}

/-- Projection of the translation subgroup in §5.1. Geometric divisibility
is only used at the positive integer N / ℓ. -/
theorem translation_projection (T : AddSubgroup A)
    (hN : 0 < N) (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (divisible : ∀ n : ℕ, 0 < n → ∀ v : A, ∃ t : A, n • t = v)
    (torsion : ∀ t ∈ T, N • t = 0)
    (remond : ∀ t : A, N • t = 0 → c • t ∈ T) :
    (fun t : A => (N / ℓ) • t) '' (T : Set A) = {u : A | ℓ • u = 0} := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (Criterion.kummer_division hd t).trans (torsion t ht)
  · intro hu
    obtain ⟨v, hv, hcv⟩ := Criterion.kummer_coprime hc u hu
    have hp : 0 < N / ℓ := Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.pos_of_dvd_of_pos hd hN)
    obtain ⟨t, ht⟩ := divisible _ hp v
    have htN : N • t = 0 := (Criterion.kummer_division hd t).symm.trans (by rw [ht, hv])
    exact ⟨c • t, remond t htN, (smul_comm (N / ℓ) c t).trans (by rw [ht, hcv])⟩

/-- The projected orbit of a division point gives the required shear. -/
theorem remond_shear {G : Type*} [Group G] [DistribMulAction G A]
    (hN : 0 < N) (hd : ℓ ∣ N) (hc : c.Coprime ℓ) (q : A)
    (divisible : ∀ n : ℕ, 0 < n → ∀ v : A, ∃ t : A, n • t = v)
    (orbit : ∀ t : A, N • t = 0 → ∃ g : G, g • q = q + c • t)
    (u : A) (hu : ℓ • u = 0) :
    ∃ g : G, (N / ℓ) • (g • q - q) = u := by
  exact Criterion.kummer_mixed hd hc q
    (fun v _ => divisible _ (Nat.div_pos (Nat.le_of_dvd hN hd)
      (Nat.pos_of_dvd_of_pos hd hN)) v) orbit u hu

end Q484.Mixed
