import Q484.Local.LiftEnvelope
import Q484.Smooth.Principal
import Q484.HeightGrid.MarkDyadic

namespace Q484.PositiveSection
open Q484.Local Q484.Smooth Q484.HeightGrid Q484.Division NumberField IsDedekindDomain MvPolynomial
variable {F I U : Type} [Field F] [NumberField F]

theorem zeroQClear {root x : F} {b bitsMax : ℕ} (hr : root ^ 2 = -1)
    (hb : b ≤ bitsMax) (hx : ∃ a c : ℤ, (2:F)^b * x = (a:F) + (c:F) * root) :
    IdealClears (Ideal.span {(↑((2:ℕ)^bitsMax):𝓞 F)}) x := by
  have hi : IsIntegral ℤ root := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hr]
    exact isIntegral_one.neg
  obtain ⟨a,c,he⟩ := hx
  apply idealClears_natCast
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_add_cancel hb, pow_add, mul_assoc, he]
  let S := (integralClosure ℤ F).toSubring
  have hz (n : ℤ) : (n : F) ∈ S := by
    have h : n • (1 : F) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem n
    rwa [zsmul_eq_mul, mul_one] at h
  exact S.mul_mem (S.pow_mem (by simp) _)
    (S.add_mem (hz _) (S.mul_mem (hz _) hi))

theorem zeroQEnvelope (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (B : ℝ) (hB : 0 ≤ B) (r₀ : U → ℝ) (r : ℝ) (hr₀ : ∀ u, r₀ u ≤ r)
    (ha : ∀ u (τ : F →+* ℂ) m, ‖τ ((q u).coeff m)‖ ≤ B * Real.exp (r₀ u) + 2 / (2:ℝ)^(bits u)) :
    jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z)
      (bitsMax * Real.log 2 + Real.log (max 1 (B * Real.exp r + 2))) := by
  have hlog : Real.log (((2:ℕ)^bitsMax:ℕ):ℝ) = bitsMax * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [← hlog]
  refine principal_joint_envelope _ _ (by positivity) _ ?_ ?_
  · rintro _ ⟨u,m,rfl⟩
    exact zeroQClear hr (hb u) (hden u m)
  · rintro _ ⟨u,m,rfl⟩ τ
    exact (ha u τ m).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr₀ u)) hB)
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))

theorem zeroQReceiving {K M : Type} [Field K] [NumberField K] [Algebra K F]
    [NormedField M] [Algebra K M] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] M))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root) :
    ∀ t u m, ‖σ t ((q u).coeff m)‖ ≤ (2:ℝ)^bitsMax := by
  intro t u m
  rw [hs]
  have hc := zeroQClear hr (hb u) (hden u m)
  have h := receive_dyadic p place t (bits := bitsMax) (power := 1) (x := (q u).coeff m)
    (by rwa [pow_one])
  rw [mul_one] at h
  exact h.trans (pow_le_pow_left₀ (by split <;> norm_num) (by split <;> norm_num) _)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroQEnvelope
#print axioms Q484.PositiveSection.zeroQReceiving

