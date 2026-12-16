import Q484.Scales.Absorption
import Q484.TraceFull.FloorScale
namespace Q484.OnePlaceFull
open Filter Q484.Scales Asymptotics Q484.TraceFull
set_option maxHeartbeats 2500000

private theorem countSteps {U L n : ℕ} (hu : 1 ≤ U) (hl : L ≤ U) (hn : n ≤ U) :
    (2+(L+1)+(L+1)*n)*(U^100+1) ≤ 12*U^102 := by
  have h1 : 1 ≤ U^100 := one_le_pow₀ hu
  have h2 : U ≤ U^2 := by simpa using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  have hh : 2+(L+1)+(L+1)*n ≤ 6*U^2 := by
    have h := Nat.mul_le_mul (show L+1 ≤ 2*U by omega) hn
    rw [mul_assoc,← sq] at h
    omega
  refine (Nat.mul_le_mul hh (show U^100+1 ≤ 2*U^100 by omega)).trans_eq ?_
  ring

theorem realReceiverBudget {m : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (m i : ℝ)))
    (k : ℕ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in atTop,
    let P := (m i:ℝ) * (D i)^(2*a)
    let U := auxU k (m i)
    let H := (2:ℝ)^((m i:ℝ)*smoothR (m i)^c)
    let δ := (2:ℝ)^(-30*P)
    ∀ L n : ℕ, 1 ≤ U → L ≤ U → n ≤ U →
    let B := max (H*H^L) H
    let loss := H*(δ*H^L)
    1 ≤ H ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ 1 ≤ B ∧ loss ≤ 1 ∧
      H * (loss * B^n * H) * (H * (B^n * H)) ^ (U^100) ≤ (2:ℝ)^(-P) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [h.absorb k 12 102 c (show 0 < 2*a by positivity), hd.eventually (eventually_ge_atTop 0)] with i absorb hd₀
  intro P U H δ L n hu hl hn B loss
  have hp : 0 ≤ P := by unfold P; positivity
  have hr := smoothR_pos (m i)
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) (by positivity)
  have hH₀ := zero_le_one.trans hH
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have heq : B = H^(L+1) := by
    unfold B
    rw [max_eq_left (le_mul_of_one_le_right hH₀ (one_le_pow₀ hH)),pow_succ']
  have hB : 1 ≤ B := by rw [heq]; exact one_le_pow₀ hH
  have hle : δ * H^(12*U^102) ≤ (2:ℝ)^(-P) := by
    unfold δ H
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have aux : 12*(U:ℝ)^102*smoothR (m i)^c ≤ (D i:ℝ)^(2*a) := by
      refine le_trans ?_ (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hd₀) (by positivity))
      simpa only [U,Real.rpow_ofNat] using absorb
    have hx : (m i:ℝ) * smoothR (m i)^c * ((12*U^102:ℕ):ℝ) ≤ P := by
      push_cast
      unfold P
      convert mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α := ℝ) (m i)) using 1
      ring
    linarith
  have count := countSteps hu hl hn
  have hsmall : loss ≤ 1 := by
    have hsub : L+1 ≤ 12*U^102 := by
      refine le_trans ?_ count
      exact (show L+1 ≤ 2+(L+1)+(L+1)*n by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc
      loss = δ * H^(L+1) := by unfold loss; rw [pow_succ']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hsub) hδ
      _ ≤ _ := hle
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)
  refine ⟨hH,hδ,hδ₁,hB,hsmall,?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH count) hδ).trans hle)
  rw [heq]
  unfold loss
  let z := 2+(L+1)+(L+1)*n
  have h₁ : H * (H * (δ * H^L) * (H^(L+1))^n * H) = δ * H^z := by
    unfold z
    rw [pow_add H (2+(L+1)),pow_add H 2,pow_mul H (L+1),pow_succ H L]
    ring
  have h₂ : H * ((H^(L+1))^n * H) ≤ H^z := by
    rw [show H * ((H^(L+1))^n * H) = H^(2+(L+1)*n) by
      rw [pow_add H 2,pow_mul H (L+1)]; ring]
    exact pow_le_pow_right₀ hH (by unfold z; omega)
  rw [h₁,pow_mul H (2+(L+1)+(L+1)*n) (U^100+1),pow_succ' (H^z) (U^100),← mul_assoc δ (H^z) ((H^z)^(U^100))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)

#print axioms realReceiverBudget
end Q484.OnePlaceFull



