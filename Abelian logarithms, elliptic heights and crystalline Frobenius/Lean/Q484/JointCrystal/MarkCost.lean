import Q484.JointCrystal.ResetMarks

namespace Q484.JointCrystal
open Q484.Crystal Real Filter

variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

private theorem tensor_cost (I : Type) [Fintype I] (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ exp (m:ℝ) ∧ ∀ M : Matrix I I ℂ,
      (∀ a b, ‖M a b‖ ≤ exp (m:ℝ)^10) → ‖tensorCLM k M‖ ≤ exp ((m:ℝ)^4) := by
  filter_upwards [eventually_ge_atTop (Fintype.card I), eventually_ge_atTop (11*k+1)] with m hc hk
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hb : (Fintype.card I : ℝ) ≤ exp (m:ℝ) := by
    have hc' : (Fintype.card I : ℝ) ≤ (m:ℝ) := by exact_mod_cast hc
    linarith [Real.add_one_le_exp (m:ℝ)]
  refine ⟨by linarith [Real.add_one_le_exp (m:ℝ)], ?_⟩
  intro M h
  have rows (a : I) : ∑ b, ‖M a b‖ ≤ exp (m:ℝ)^11 := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun b _ => h a b)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (11:ℕ) = 10+1 by rfl, pow_succ' (exp (m:ℝ)) 10]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply (tensorCLM_norm k M _ (by positivity : 0 ≤ exp (m:ℝ)^11) rows).trans
  rw [← pow_mul, ← exp_nat_mul, exp_le_exp]
  have hle : ((11*k:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 11*k ≤ m by omega)
  exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (m:ℝ))).trans
    (by rw [← sq]; exact pow_le_pow_right₀ hm (by decide))

private theorem cost_add {B : ℝ} (hb : 2 ≤ B) {a b : ℂ} {n : ℕ}
    (ha : ‖a‖ ≤ B^n) (hc : ‖b‖ ≤ B^n) : ‖a+b‖ ≤ B^(n+1) := by
  rw [pow_succ']
  apply (norm_add_le _ _).trans
  have : 0 ≤ B := by linarith
  exact (add_le_add ha hc).trans (by rw [← two_mul]; gcongr)

private theorem cost_sub {B : ℝ} (hb : 2 ≤ B) {a b : ℂ} {n : ℕ}
    (ha : ‖a‖ ≤ B^n) (hc : ‖b‖ ≤ B^n) : ‖a-b‖ ≤ B^(n+1) := by
  rw [sub_eq_add_neg]
  exact cost_add hb ha (by rw [norm_neg]; exact hc)

private theorem cost_mul {B : ℝ} {a b : ℂ} {n d : ℕ}
    (ha : ‖a‖ ≤ B^n) (hc : ‖b‖ ≤ B^d) : ‖a*b‖ ≤ B^(n+d) := by
  rw [norm_mul, pow_add]
  exact mul_le_mul ha hc (norm_nonneg _) ((norm_nonneg _).trans ha)

set_option maxHeartbeats 900000 in
theorem pure_cost_eventually (ι κ : Type) [Fintype (Col ι κ)] (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ U B V : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a b, ‖U a b‖ ≤ exp (m:ℝ)) → (∀ a b, ‖B a b‖ ≤ exp (m:ℝ)) →
      (∀ a b, ‖V⁻¹ a b‖ ≤ exp (m:ℝ)) →
      ‖tensorCLM k (pureColMatrix (ι := ι) (κ := κ) (U * B * V⁻¹))‖ ≤ exp ((m:ℝ)^4) := by
  filter_upwards [tensor_cost (Col ι κ) k] with m hm
  classical
  intro U B V hu hb hv
  let r := exp (m:ℝ)
  have hr : 1 ≤ r := le_trans (by norm_num) hm.1
  have hmul (A C : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
      (ha : ∀ a b, ‖A a b‖ ≤ r^n) (hc : ∀ a b, ‖C a b‖ ≤ r) (a b : Fin 2) :
      ‖(A*C) a b‖ ≤ r^(n+1+1) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    apply cost_add hm.1
    · exact cost_mul (ha _ _) (by rw [pow_one]; apply hc)
    · exact cost_mul (ha _ _) (by rw [pow_one]; apply hc)
  have h := hmul _ _ 3 (hmul U B 1 (by simpa [r] using hu) hb) hv
  have he (a b : Fin 2) : ‖(U * B * V⁻¹) a b‖ ≤ r^10 :=
    (h a b).trans (pow_le_pow_right₀ hr (by decide))
  have ho : 1 ≤ r^10 := one_le_pow₀ hr
  apply hm.2
  intro a b
  change _ ≤ r^10
  have diag : ‖(if a = b then (1:ℂ) else 0)‖ ≤ r^10 := by
    split
    · simpa using ho
    · simpa using (zero_le_one.trans ho)
  cases a <;> cases b <;> first | exact diag | skip
  simp only [pureColMatrix, Matrix.of_apply]
  split
  · apply he
  · simpa using (zero_le_one.trans ho)

end Q484.JointCrystal
namespace Q484.JointCrystal
open Q484.Crystal Real Filter

set_option maxHeartbeats 900000 in
theorem reset_cost_eventually (ι κ : Type) [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (i j : κ → ι) (e : ℂ) (x y : Col ι κ → ℂ),
      ‖e‖ ≤ exp (m:ℝ) → ‖(x .scalar)⁻¹‖ ≤ exp (m:ℝ) →
      (∀ a b, ‖x (.log a b)‖ ≤ exp (m:ℝ)) → (∀ a b, ‖y (.log a b)‖ ≤ exp (m:ℝ)) →
      (∀ a, ‖x (.center a)‖ ≤ exp (m:ℝ)) → (∀ a, ‖y (.center a)‖ ≤ exp (m:ℝ)) →
      ‖resetOp k i j e x y‖ ≤ exp ((m:ℝ)^4) := by
  filter_upwards [tensor_cost (Col ι κ) k] with m hm
  intro i j e x y he hi hx hy hc hd
  let r := exp (m:ℝ)
  have hr : 1 ≤ r := le_trans (by norm_num) hm.1
  have firstPow {z : ℂ} (h : ‖z‖ ≤ r) : ‖z‖ ≤ r^1 := by rwa [pow_one]
  have grow {z : ℂ} {a b : ℕ} (h : ‖z‖ ≤ r^a) (hab : a ≤ b) : ‖z‖ ≤ r^b :=
    h.trans (pow_le_pow_right₀ hr hab)
  have logBound (a : ι) (b : Fin 2) : ‖(x (.log a b) - y (.log a b)) / x .scalar‖ ≤ r^3 := by
    rw [div_eq_mul_inv]
    exact cost_mul (cost_sub hm.1 (firstPow (hx a b)) (firstPow (hy a b))) (firstPow hi)
  have cross (z : Col ι κ → ℂ) (hz : ∀ a b, ‖z (.log a b)‖ ≤ r) (l : κ) :
      ‖markCross i j e (resetLog x y) (logPart z) l‖ ≤ r^6 := by
    exact cost_mul (firstPow he) (cost_sub hm.1
      (cost_mul (firstPow (hz (i l) 0)) (logBound (j l) 1))
      (cost_mul (firstPow (hz (i l) 1)) (logBound (j l) 0)))
  have center (l : κ) : ‖resetCenter i j e x y l‖ ≤ r^8 := by
    rw [resetCenter, div_eq_mul_inv]
    exact cost_mul (cost_sub hm.1
      (grow (cost_sub hm.1 (firstPow (hd l)) (firstPow (hc l))) (by decide : 2 ≤ 6))
      (cross x hx l)) (firstPow hi)
  unfold resetOp
  apply hm.2
  intro a b
  rw [markMatrix, jetMatrix, LinearMap.toMatrix'_apply]
  let z : Col ι κ → ℂ := Pi.single b 1
  have hz (u : Col ι κ) : ‖z u‖ ≤ r^1 := by
    apply firstPow
    simp only [z, Pi.single_apply]
    split <;> simp <;> linarith
  have hz' (u : Col ι κ) : ‖z u‖ ≤ r^10 := grow (hz u) (by decide)
  change _ ≤ r^10
  cases a with
  | scalar => exact hz' .scalar
  | fixed l t => exact hz' (.fixed l t)
  | moving l t =>
    simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mulVec]
    exact hz' (.moving l t)
  | center l =>
    change ‖z (.center l) + markCross i j e (resetLog x y) (logPart z) l +
      z .scalar * resetCenter i j e x y l‖ ≤ r^10
    have hcross := cross z (fun u t => by simpa only [pow_one] using hz (.log u t)) l
    exact cost_add hm.1
      (grow (cost_add hm.1 (grow (hz (.center l)) (by decide : 1 ≤ 6)) hcross)
        (by decide : 7 ≤ 9)) (cost_mul (hz .scalar) (center l))
  | log l t =>
    simp only [jetMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mulVec, Sum.elim_inl]
    have hlog : ‖(if t = 0 then -(resetLog x y l).1 else -(resetLog x y l).2)‖ ≤ r^3 := by
      split <;> rw [norm_neg]
      · exact logBound l 0
      · exact logBound l 1
    exact grow (cost_add hm.1 (grow (hz (.log l t)) (by decide : 1 ≤ 4))
      (cost_mul (hz .scalar) hlog)) (by decide : 5 ≤ 10)

end Q484.JointCrystal


