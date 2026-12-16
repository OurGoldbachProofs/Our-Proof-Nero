import Q484.Crystal.PDChange

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {I : Ideal R} (h : DividedPowers I) {δ : R}

def pdAtZero (δ : R) : R[X] →ₗ[R] R where
  toFun P := pdEvaluate h δ (pdIntegral 0 P)
  map_add' P Q := by
    have e : pdExpansion 0 (P+Q) = pdExpansion 0 P + pdExpansion 0 Q := by
      ext n
      simp [pdExpansion_apply, add_mul]
    simp only [pdIntegral,e,map_add]
  map_smul' a P := by
    have e : pdExpansion 0 (a • P) = a • pdExpansion 0 P := by
      ext n
      simp [pdExpansion_apply,mul_assoc]
    simp only [pdIntegral,e,map_smul,RingHom.id_apply]

theorem pdAtZero_pow (δ : R) (n : ℕ) :
    pdAtZero h δ (X^n) = (n.factorial : R) * h.dpow (n+1) δ := by
  have e : pdExpansion 0 (X^n : R[X]) = Finsupp.single n (n.factorial : R) := by
    ext i
    by_cases hi : n = i
    · subst i; simp [pdExpansion_apply]
    simp [pdExpansion_apply,coeff_X_pow,Ne.symm hi]
  change pdEvaluate h δ (pdPrimitive (pdExpansion 0 (X^n))) = _
  rw [e,pdPrimitive_single]
  simp [pdEvaluate]

def pdWeighted (δ : R) (n : ℕ) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun i => LinearMap.toSpanSingleton R R
    ((((n+1+i).factorial / (n+1) : ℕ) : R) * h.dpow (n+1+i+1) δ)

theorem pdWeighted_pow (δ : R) (n i : ℕ) :
    pdWeighted h δ n (X^i) =
      (((n+1+i).factorial / (n+1) : ℕ) : R) * h.dpow (n+1+i+1) δ := by
  rw [show (X^i : R[X]) = monomial i 1 by simp [← C_mul_X_pow_eq_monomial]]
  simp [pdWeighted]

private theorem fac_div (n i : ℕ) :
    (n+1)*((n+1+i).factorial / (n+1)) = (n+1+i).factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))

theorem pdWeighted_mul (δ : R) (n : ℕ) (P : R[X]) :
    (n+1 : R) * pdWeighted h δ n P = pdAtZero h δ (X^(n+1)*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, map_add, mul_add, map_add, hp, hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm,
      map_smul, map_smul, pdWeighted_pow, ← pow_add, pdAtZero_pow]
    have he := congrArg (Nat.cast : ℕ → R) (fac_div n i)
    rw [Nat.cast_mul, Nat.cast_succ] at he
    simp only [smul_eq_mul]
    rw [← he]
    ring

private theorem dpow_step (hd : δ ∈ I) (n : ℕ) :
    δ * h.dpow n δ = (n+1 : R) * h.dpow (n+1) δ := by
  have e := h.mul_dpow (m := 1) (n := n) hd
  rw [h.dpow_one hd, Nat.add_comm 1 n, Nat.choose_one_right, Nat.cast_succ] at e
  exact e

private theorem pdWeighted_step (hd : δ ∈ I) (n i : ℕ) :
    (n.factorial : R) * δ^i * h.dpow (n+1) δ =
      (((n+1+i).factorial / (n+1) : ℕ) : R) * h.dpow (n+1+i) δ := by
  induction i with
  | zero =>
    have e : (n+1).factorial / (n+1) = n.factorial := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      simpa only [Nat.add_zero] using (fac_div n 0).trans (Nat.factorial_succ n)
    simp [e]
  | succ i ih =>
    have e : (n+1+i.succ).factorial / (n+1) =
        (n+1+i+1)*((n+1+i).factorial / (n+1)) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      rw [fac_div,mul_left_comm,fac_div,Nat.add_succ,Nat.factorial_succ]
    rw [e, Nat.cast_mul,Nat.cast_succ, Nat.add_succ, pow_succ]
    linear_combination δ * ih +
      ((((n+1+i).factorial / (n+1) : ℕ) : R)) * dpow_step h hd (n+1+i)

theorem pdWeighted_derivative (hd : δ ∈ I) (n : ℕ) (P : R[X]) :
    pdAtZero h δ (X^n*P) + pdWeighted h δ n (derivative P) =
      (n.factorial : R) * P.eval δ * h.dpow (n+1) δ := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [mul_add,map_add,map_add,map_add,eval_add]
    linear_combination hp + hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul,
      ← pow_add, pdAtZero_pow, map_smul, map_smul, eval_smul, eval_pow, eval_X]
    cases i with
    | zero => simp; ring
    | succ i =>
      rw [derivative_X_pow, ← smul_eq_C_mul, map_smul, pdWeighted_pow,
        show n + i.succ = n+1+i by omega]
      have e := congrArg (Nat.cast : ℕ → R) (fac_div n i)
      rw [Nat.cast_mul, Nat.cast_succ] at e
      have es := pdWeighted_step h hd n i.succ
      have en : (n+1+i.succ).factorial / (n+1) =
          (n+1+i+1)*((n+1+i).factorial / (n+1)) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
        rw [fac_div,mul_left_comm,fac_div,Nat.add_succ,Nat.factorial_succ]
      rw [en, Nat.cast_mul, Nat.add_succ (n+1) i, pow_succ] at es
      simp only [Nat.cast_add, Nat.cast_one] at es
      simp only [Nat.add_sub_cancel, Nat.cast_succ, smul_eq_mul]
      rw [← e]
      linear_combination -a * es

theorem pdAtZero_chain_pow (hd : δ ∈ I) (G : R[X]) (n : ℕ) :
    pdAtZero h δ ((X*G)^n * derivative (X*G)) =
      pdAtZero h ((X*G).eval δ) (X^n) := by
  have e := pdWeighted_derivative h hd n (G^(n+1))
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc (C _),
    ← smul_eq_C_mul, map_smul, smul_eq_mul, Nat.cast_succ, pdWeighted_mul,
    eval_pow] at e
  rw [pdAtZero_pow,eval_mul,eval_X,mul_comm δ,h.dpow_mul hd]
  rw [show (X*G)^n * derivative (X*G) =
        X^n * G^(n+1) + X^(n+1)*(G^n * derivative G) by
        rw [derivative_mul,derivative_X]; ring, map_add, e]
  ring

theorem pdAtZero_chain (hd : δ ∈ I) (G P : R[X]) :
    pdAtZero h δ (P.comp (X*G) * derivative (X*G)) =
      pdAtZero h ((X*G).eval δ) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_comp,add_mul,map_add,map_add,hp,hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp,C_comp,pow_comp,X_comp,mul_assoc,
      ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul,map_smul,pdAtZero_chain_pow h hd]

theorem pdIntegral_comp (hd : δ ∈ I) (x : R) (P Q : R[X]) :
    pdEvaluate h δ (pdIntegral x (P.comp Q * derivative Q)) =
      pdEvaluate h (Q.eval (x+δ) - Q.eval x) (pdIntegral (Q.eval x) P) := by
  have tr (y b : R) (F : R[X]) :
      pdEvaluate h b (pdIntegral y F) = pdAtZero h b (F.comp (X+C y)) := by
    change _ = pdEvaluate h b (pdIntegral 0 _)
    have e : pdExpansion 0 (F.comp (X+C y)) = pdExpansion y F := by
      ext i
      rw [pdExpansion_apply,pdExpansion_apply,taylor_zero]
      rfl
    rw [pdIntegral,pdIntegral,e]
  obtain ⟨G,hG⟩ := X_dvd_iff.mpr (show (Q.comp (X+C x) - C (Q.eval x)).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add,eval_C,sub_self])
  have e := pdAtZero_chain h hd G (P.comp (X+C (Q.eval x)))
  rw [← hG,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,
    derivative_sub,derivative_C,sub_zero,derivative_comp,derivative_add,derivative_X,
    derivative_C,add_zero,one_mul,eval_sub,eval_comp,eval_add,eval_X,eval_C,eval_C,
    add_comm δ x] at e
  rw [tr,tr,mul_comp,comp_assoc]
  exact e

theorem pdIntegral_nonlinear {S : Type*} [CommRing S] {J : Ideal S}
    (k : DividedPowers J) (f : R →+* S) (hf : h.IsDPMorphism k f)
    (hd : δ ∈ I) (x : R) (y z : S) (hy : z-y ∈ J)
    (P : R[X]) (Q : S[X]) (hx : f x = Q.eval y) (hz : f (x+δ) = Q.eval z) :
    f (pdEvaluate h δ (pdIntegral x P)) =
      pdEvaluate k (z-y) (pdIntegral y ((P.map f).comp Q * derivative Q)) := by
  rw [pdIntegral_baseChange h k f hf hd,pdIntegral_comp k hy,show y + (z-y) = z by abel,
    ← hz,← hx,map_add,add_sub_cancel_left]

end
end Q484.Crystal



