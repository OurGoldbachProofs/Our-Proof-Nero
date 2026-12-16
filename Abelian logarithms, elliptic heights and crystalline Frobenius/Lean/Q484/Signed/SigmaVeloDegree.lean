import Q484.Signed.SigmaVelo

namespace Q484.Signed
open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem cm_velo_prod (t : ι → K) (e : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, (X-C (t i))^e i).Monic ∧
    (∏ i ∈ s, (X-C (t i))^e i).natDegree = ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h := (monic_X_sub_C (t i)).pow (e i)
    exact ⟨h.mul ih.1, by rw [natDegree_mul h.ne_zero ih.1.ne_zero, ih.2,
      natDegree_pow, natDegree_X_sub_C, mul_one]⟩

theorem sigma_velo_degree (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K) (l : K) :
    (sigmaVeloA t e c u w).Monic ∧
    (sigmaVeloA t e c u w).natDegree = 1 + ∑ i, e i ∧
    (sigmaVeloB t e l).natDegree < (sigmaVeloA t e c u w).natDegree := by
  let P := ∏ i, (X-C (t i))^e i
  let Q := ∑ i, (C (u i)*(X-C (t i))^(e i-1)+C (w i)) *
    ∏ j ∈ Finset.univ.erase i, (X-C (t j))^e j
  have mp : P.Monic := (cm_velo_prod t e Finset.univ).1
  have dp : P.natDegree = ∑ i, e i := (cm_velo_prod t e Finset.univ).2
  have dq : Q.natDegree ≤ ∑ i, e i := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [(cm_velo_prod t e (Finset.univ.erase i)).2,
      ← Finset.add_sum_erase _ e (Finset.mem_univ i)]
    refine Nat.add_le_add ((natDegree_add_le _ _).trans (max_le ?_ ?_)) le_rfl
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
      omega
    · simp
  have mx : (X+C c).Monic := by simpa using monic_X_sub_C (-c)
  have dx : (X+C c).natDegree = 1 := by simpa using natDegree_X_sub_C (-c)
  have dm : ((X+C c)*P).natDegree = 1 + ∑ i, e i := by
    rw [natDegree_mul mx.ne_zero mp.ne_zero, dx, dp]
  have lt : Q.degree < ((X+C c)*P).degree := by
    rw [degree_eq_natDegree (mx.mul mp).ne_zero,dm]
    have hq : Q.natDegree < 1 + ∑ i, e i := dq.trans_lt (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  change ((X+C c)*P + Q).Monic ∧ ((X+C c)*P + Q).natDegree = _ ∧
    (C (l^2)*P).natDegree < ((X+C c)*P + Q).natDegree
  have add : ((X+C c)*P + Q).natDegree = 1 + ∑ i, e i := by
    rw [natDegree_add_eq_left_of_degree_lt lt,dm]
  refine ⟨(mx.mul mp).add_of_left lt,add,?_⟩
  rw [add]
  exact (natDegree_C_mul_le _ _).trans_lt (by rw [dp]; omega)

theorem sigma_velo_eval (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K) (l x : K)
    (hx : ∀ i, x ≠ t i) (he : ∀ i, 0 < e i) :
    (sigmaVeloA t e c u w).eval x / (sigmaVeloB t e l).eval x =
      (x+c+∑ i, (u i/(x-t i)+w i/(x-t i)^e i))/l^2 := by
  let P := ∏ i, (x-t i)^e i
  have np : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (sub_ne_zero.mpr (hx i))
  have h (i : ι) : (u i*(x-t i)^(e i-1)+w i) *
      (∏ j ∈ Finset.univ.erase i, (x-t j)^e j) =
      (u i/(x-t i)+w i/(x-t i)^e i)*P := by
    unfold P
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (x-t j)^e j) (Finset.mem_univ i),
      ← mul_assoc, add_mul _ _ ((x-t i)^e i), div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (hx i)))]
    have eq : (x-t i)^e i = (x-t i)*(x-t i)^(e i-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (he i)]
    rw [eq,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (hx i))]
  change evalRingHom x (sigmaVeloA t e c u w) / evalRingHom x (sigmaVeloB t e l) = _
  simp only [sigmaVeloA,sigmaVeloB,map_sum,map_prod,map_add,map_mul,map_pow,map_sub,
    coe_evalRingHom,eval_X,eval_C]
  simp_rw [h]
  rw [← Finset.sum_mul,← add_mul]
  exact mul_div_mul_right _ _ np

end Q484.Signed


