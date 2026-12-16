import Q484.Tensor.CoordinateCards

namespace Q484.Tensor

private theorem tileFineAux {d q w : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : q*w*2 ≤ d) (n : ℕ) (hn : (n:ℝ) ≤ w) :
    (d+q)^n*w ≤ d^n*(w+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h' : (n:ℝ) ≤ w := by linarith
    have hs : (w+n)*q ≤ d := by
      nlinarith [mul_le_mul_of_nonneg_right h' hq]
    calc
      _ = ((d+q)^n*w)*(d+q) := by rw [pow_succ]; ring
      _ ≤ (d^n*(w+n))*(d+q) := mul_le_mul_of_nonneg_right (ih h') (by positivity)
      _ = d^n*((w+n)*d+(w+n)*q) := by ring
      _ ≤ d^n*((w+n)*d+d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem tileFine {d Q f U : ℕ} (h : Q*f*2*U^1000 ≤ d) (hu : 2 ≤ U) :
    ((d+Q-1 : ℕ) : ℝ)^f ≤ (d:ℝ)^f*(1+1/(U:ℝ)^1000) := by
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hu0 : 0 < (U:ℝ) := by linarith
  by_cases hf : f = 0
  · subst f
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
  have h' : (Q:ℝ)*((f:ℝ)*U^1000)*2 ≤ d := by
    rw [show (Q:ℝ)*((f:ℝ)*U^1000)*2 = (Q:ℝ)*f*2*U^1000 by ring]
    exact_mod_cast h
  have hn : (f:ℝ) ≤ (f:ℝ)*U^1000 :=
    le_mul_of_one_le_right hf0.le (one_le_pow₀ hu')
  have hbase : ((d+Q-1 : ℕ):ℝ) ≤ (d:ℝ)+Q := by exact_mod_cast Nat.sub_le (d+Q) 1
  refine (pow_le_pow_left₀ (by positivity) hbase f).trans ?_
  refine le_of_mul_le_mul_right ?_ (mul_pos hf0 (pow_pos hu0 1000))
  refine (tileFineAux (Nat.cast_nonneg d) (Nat.cast_nonneg Q) h' f hn).trans ?_
  rw [mul_assoc ((d:ℝ)^f)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg d) f)
  rw [add_mul, one_mul, ← mul_assoc (1 / (U:ℝ)^1000),
    mul_comm (1 / (U:ℝ)^1000) (f:ℝ), mul_assoc (f:ℝ) (1 / (U:ℝ)^1000),
    div_mul_cancel₀ _ (by positivity : (U:ℝ)^1000 ≠ 0), mul_one]

theorem tileFineCancel {d Q f U X Y : ℕ} (h : Q*f*2*U^1000 ≤ d) (hu : 2 ≤ U)
    (hd : 0 < d) (hc : d^f*Y ≤ (d+Q-1)^f*X) :
    (Y:ℝ) ≤ (1+1/(U:ℝ)^1000)*X := by
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^f by positivity)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tileFine h hu) (Nat.cast_nonneg X))
  exact_mod_cast hc


open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096

private theorem fine_padding (d Q n f y : ℕ) (hQ : 0 < Q) :
    (d*n)^f * y ≤ (n*Q)^f * tileRows d Q ^ f * y ∧
    d^f * ((n*Q)^f * tileRows d Q ^ f * y) ≤ (d+Q-1)^f * ((d*n)^f * y) := by
  have hi : tileRows d Q * Q ≤ d + Q - 1 := Nat.div_mul_le_self _ _
  have he : (n*Q)^f * tileRows d Q ^ f * y = (tileRows d Q * Q)^f * (n^f*y) := by
    simp only [mul_pow]
    ring
  rw [he, mul_pow d n, Nat.mul_assoc]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tileRows_cover d Q hQ) f)
  · rw [← Nat.mul_assoc (d^f) _ (n^f*y), ← Nat.mul_assoc ((d+Q-1)^f) _ (n^f*y),
      Nat.mul_comm (d^f)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi f))


theorem coordinateTileFine {σ Λ D : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ]
    [Fintype D] {n₀ N : ℕ} [NeZero N] (full : Finset σ)
    (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
    (m d₀ U : ℕ) (e : Λ ≃ D × H) (q : Fin n₀ → ℕ) (hq : ∀ i, 0 < q i)
    [∀ i, NeZero (N*q i)] (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀))
    (hd : 0 < d₀) (hu : 2 ≤ U) (h : (∏ i, q i)*full.card*2*U^1000 ≤ d₀) :
    let A' := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let S := Fintype.card (↥full → Fin m × Λ)
    S ≤ Fintype.card A' * Fintype.card I ∧
      (Fintype.card A' : ℝ) * Fintype.card I ≤ (S : ℝ)*(1+1/(U:ℝ)^1000) := by
  intro A' I S
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hm
  have hs : S = (d₀*N^n₀)^full.card * Fintype.card D^full.card := by
    unfold S
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_congr e, Fintype.card_prod, mul_comm (Fintype.card D) (Fintype.card H),
      ← mul_assoc, hm, mul_pow]
  have ha : Fintype.card A' * Fintype.card I =
      (N^n₀*(∏ i,q i))^full.card * tileRows d₀ (∏ i,q i)^full.card * Fintype.card D^full.card := by
    unfold A' I
    rw [Fintype.card_prod, coordinate_card_A, coordinate_card_I, Fintype.card_fun,
      Fintype.card_coe, mul_right_comm]
  rw [← Nat.cast_mul, ha, hs]
  obtain ⟨hl,hr⟩ := fine_padding d₀ (∏ i,q i) (N^n₀) full.card (Fintype.card D^full.card)
    (Finset.prod_pos fun i _ => hq i)
  exact ⟨hl, (tileFineCancel h hu hd hr).trans_eq (mul_comm _ _)⟩

end Q484.Tensor
