import Mathlib

namespace Q484.Criterion

variable {A G : Type*} [AddCommGroup A] [Group G] [DistribMulAction G A]

/-- Lines 1313–1316. The division point passed to Bertrand's theorem. -/
theorem kummer_division {N ℓ : ℕ} (hd : ℓ ∣ N) (q : A) :
    ℓ • ((N / ℓ) • q) = N • q := by
  rw [← mul_smul, Nat.mul_div_cancel' hd]

/-- Bertrand Thm. 5.2 and (i), p.19 supplies fullness on the smaller
division point for the action over the all-torsion field. -/
theorem kummer_reduce {N ℓ : ℕ} (hd : ℓ ∣ N) (q : A)
    (full : ∀ y : A, ℓ • y = N • q →
      ∀ u : A, ℓ • u = 0 → ∃ g : G, g • y = y + u)
    (u : A) (hu : ℓ • u = 0) :
    ∃ g : G, (N / ℓ) • (g • q - q) = u := by
  obtain ⟨g, hg⟩ := full _ (kummer_division hd q) u hu
  exact ⟨g, by rw [smul_sub, ← smul_comm g (N / ℓ) q, hg, add_sub_cancel_left]⟩

/-- Multiplication by c surjects on the ℓ-torsion. -/
theorem kummer_coprime {c ℓ : ℕ} (hc : c.Coprime ℓ)
    (u : A) (hu : ℓ • u = 0) :
    ∃ v : A, ℓ • v = 0 ∧ c • v = u := by
  refine ⟨Nat.gcdA c ℓ • u, ?_, ?_⟩
  · rw [smul_comm, hu, smul_zero]
  · have h := congrArg (fun z : ℤ => z • u) (Nat.gcd_eq_gcd_ab c ℓ)
    change Nat.gcd c ℓ = 1 at hc
    simp only [hc, Nat.cast_one, one_smul, add_smul, mul_smul, natCast_zsmul] at h
    rw [smul_comm ℓ (Nat.gcdB c ℓ) u, hu, smul_zero, add_zero] at h
    exact h.symm

/-- Lines 1350–1351. Rémond (CD, Thm. 17, (7.1), Appendix A)
supplies the orbit inclusion over the N-torsion field. Division by
N/ℓ is only needed on ℓ-torsion. -/
theorem kummer_mixed {N ℓ c : ℕ} (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (q : A)
    (liftTorsion : ∀ v : A, ℓ • v = 0 → ∃ t : A, (N / ℓ) • t = v)
    (orbit : ∀ t : A, N • t = 0 → ∃ g : G, g • q = q + c • t)
    (u : A) (hu : ℓ • u = 0) :
    ∃ g : G, (N / ℓ) • (g • q - q) = u := by
  obtain ⟨v, hv, hcv⟩ := kummer_coprime hc u hu
  obtain ⟨t, ht⟩ := liftTorsion v hv
  have htN : N • t = 0 := (kummer_division hd t).symm.trans (by rw [ht, hv])
  obtain ⟨g, hg⟩ := orbit t htN
  exact ⟨g, by rw [hg, add_sub_cancel_left, smul_comm (N / ℓ) c t, ht, hcv]⟩

end Q484.Criterion
