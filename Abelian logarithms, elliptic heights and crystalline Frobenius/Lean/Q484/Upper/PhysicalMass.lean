import Q484.Tensor.AssignedMass

namespace Q484.Upper
open Q484.Tensor

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem physicalDigit {ρ b k L : ℕ}
    (hr : ρ ≤ 2^L) (hb : b ≤ 2^L) (hk : k ≤ 2^L) :
    assignedDigitMass ρ b k ≤ (2:ℝ)^(4*L+6) := by
  let M := (2:ℝ)^L
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ M := by linarith
  have hr' : (ρ:ℝ) ≤ M := by unfold M; exact_mod_cast hr
  have hb' : (b:ℝ) ≤ M := by unfold M; exact_mod_cast hb
  have hk' : (k:ℝ) ≤ M := by unfold M; exact_mod_cast hk
  have h1 : 2 * ((b+b+k+1 : ℕ) : ℝ) ≤ 8*M := by push_cast; linarith
  have h2 : 2 * ((b+k+1 : ℕ) : ℝ) ≤ 6*M := by push_cast; linarith
  unfold assignedDigitMass
  calc
    _ ≤ 8*M + M*((6*M)*(6*M)) := by gcongr
    _ ≤ 64*M^4 := by
      have h14 : M ≤ M^4 := by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4)
      have h34 := pow_le_pow_right₀ hm (by decide : 3 ≤ 4)
      linarith only [h14, h34, pow_nonneg hm0 4]
    _ = _ := by
      rw [pow_add, Nat.mul_comm 4 L, pow_mul]
      unfold M
      ring

theorem physicalMass {Ω : Type} [Fintype Ω] {A : ℕ} {I H : Type}
    [Fintype I] [Fintype H] (ρ : Ω → ℕ) {s t N b k cut L J U n : ℕ}
    (hΩ : Fintype.card Ω ≤ 2^L)
    (hwidth : Fintype.card (Fin A × (I × H)) ≤ 2^L)
    (hr : ∀ i, ρ i ≤ 2^L) (hN : N ≤ 2^L) (hb : b ≤ 2^L) (hk : k ≤ 2^L)
    (hn : n ≤ 2^J)
    (hcut : J + 2*L + 6 + (5*L+6)*(s+2)*t + U^380 ≤ cut) :
    let mass := assignedMassBound (fun _ : Ω => A) (fun _ => I) (fun _ => H) ρ s t
      (fun _ => b) (fun _ => k) (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ))
    Real.sqrt ((n:ℝ)*mass^2/(2^(cut+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) := by
  intro mass
  let e := L + (3+L) + (5*L+6)*(s+2)*t
  have hm0 : 0 ≤ mass := by
    unfold mass assignedMassBound assignedDigitMass
    exact Finset.sum_nonneg fun i _ => by positivity
  have hm : mass ≤ (2:ℝ)^e := by
    have hw : 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ) ≤ (2:ℝ)^(3+L) := by
      rw [pow_add]
      have h : 2*(N-t*(b+s*(b+b)+b)+k+1) ≤ 2^3 * 2^L := by
        have : 0 < (2:ℕ)^L := by positivity
        omega
      exact_mod_cast h
    have hcard : (Fintype.card (Fin A × (I × H)) : ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hwidth
    have hbase (i : Ω) : (Fintype.card (Fin A × (I × H)) : ℝ) *
        assignedDigitMass (ρ i) b k ≤ (2:ℝ)^(5*L+6) := by
      rw [show 5*L+6 = L+(4*L+6) by omega, pow_add]
      exact mul_le_mul hcard (physicalDigit (hr i) hb hk)
        (by unfold assignedDigitMass; positivity) (by positivity)
    unfold mass assignedMassBound
    calc
      _ ≤ ∑ _i : Ω, (2:ℝ)^(3+L) * (((2:ℝ)^(5*L+6))^(s+2))^t := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 ≤ assignedDigitMass (ρ i) b k := by unfold assignedDigitMass; positivity
        exact mul_le_mul hw (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (hbase i) _) _) (by positivity) (by positivity)
      _ = (Fintype.card Ω : ℝ) * ((2:ℝ)^(3+L) * (((2:ℝ)^(5*L+6))^(s+2))^t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2:ℝ)^L * ((2:ℝ)^(3+L) * (((2:ℝ)^(5*L+6))^(s+2))^t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΩ) (by positivity)
      _ = _ := by
        unfold e
        rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add,
          ← Nat.mul_assoc (5*L+6) (s+2) t]
  have hc : J+e+(U^380+2) ≤ cut+1 := by unfold e; omega
  have hpow : (2:ℝ)^(J+e) / (2:ℝ)^(cut+1) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) (cut+1), ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((J+e : ℕ):ℝ) + ((U:ℝ)^380+2) ≤ ((cut+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith only [h]
  refine le_trans ?_ hpow
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, pow_add (2:ℝ) J e, mul_pow]
  have hn' : (n:ℝ) ≤ ((2:ℝ)^J)^2 := by
    exact le_trans (by exact_mod_cast hn : (n:ℝ) ≤ (2:ℝ)^J)
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  exact div_le_div_of_nonneg_right (mul_le_mul hn' (pow_le_pow_left₀ hm0 hm 2)
    (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end Q484.Upper
