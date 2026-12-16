import Q484.Signed.CMMarkConvolution

namespace Q484.Signed

variable {d : ℕ} {K : Type} [Field K]

theorem cmJetMatrix_order (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (ha : a 0 = 0) (n : ℕ) (r s : ↥S) (h : (∑ i, r.val i) < n) :
    (cmJetMatrix S a ^ n) r s = 0 := by
  induction n generalizing r with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m.val ≤ r.val
    · by_cases he : m.val = r.val
      · simp only [cmJetMatrix,Matrix.of_apply,he,le_refl,ite_true,tsub_self,ha,zero_mul]
      have lt : (∑ i, m.val i) < ∑ i, r.val i := by
        apply Finset.sum_lt_sum (fun i _ => hm i)
        by_contra hn
        apply he
        funext i
        exact le_antisymm (hm i) (le_of_not_gt fun e => hn ⟨i,Finset.mem_univ i,e⟩)
      rw [ih m (by omega),mul_zero]
    · simp only [cmJetMatrix,Matrix.of_apply,ite_eq_right hm,zero_mul]

theorem cmJetMatrix_nilpotent (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (n : ℕ) (ha : a 0 = 0) (hn : ∀ r ∈ S, (∑ i, r i) ≤ n) :
    cmJetMatrix S a ^ (n+1) = 0 := by
  ext r s
  exact cmJetMatrix_order S a ha (n+1) r s (Nat.lt_succ_of_le (hn _ r.property))

private theorem cm_jet_geom {R : Type*} [Ring R] (x : R) (m : ℕ) :
    (1-x)*(∑ k ∈ Finset.range m, x^k) = 1-x^m ∧
    (∑ k ∈ Finset.range m, x^k)*(1-x) = 1-x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,add_mul,ih.1,ih.2]
    constructor
    · rw [sub_mul,one_mul,← pow_succ']
      abel
    · rw [mul_sub,mul_one,← pow_succ]
      abel

theorem cmJetMatrix_geom (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (n : ℕ) (ha : a 0 = 0) (hn : ∀ r ∈ S, (∑ i, r i) ≤ n) :
    (1-cmJetMatrix S a)*(∑ k ∈ Finset.range (n+1), cmJetMatrix S a ^ k) = 1 ∧
    (∑ k ∈ Finset.range (n+1), cmJetMatrix S a ^ k)*(1-cmJetMatrix S a) = 1 := by
  simpa only [cmJetMatrix_nilpotent S a n ha hn,sub_zero] using
    cm_jet_geom (cmJetMatrix S a) (n+1)

theorem cmJetMatrix_inverse (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (n : ℕ) (ha : a 0 = 0) (hn : ∀ r ∈ S, (∑ i, r i) ≤ n) (c : K) (hc : c ≠ 0) :
    let V := c⁻¹ • ∑ k ∈ Finset.range (n+1), ((-c⁻¹) • cmJetMatrix S a)^k
    (c • (1 : Matrix ↥S ↥S K) + cmJetMatrix S a)*V = 1 ∧
    V*(c • (1 : Matrix ↥S ↥S K) + cmJetMatrix S a) = 1 := by
  have h := cmJetMatrix_geom S ((-c⁻¹) • a) n (by simp [ha]) hn
  rw [cmJetMatrix_smul] at h
  have he : c • (1 : Matrix ↥S ↥S K) + cmJetMatrix S a =
      c • (1 - (-c⁻¹) • cmJetMatrix S a) := by
    rw [smul_sub,neg_smul,smul_neg,smul_inv_smul₀ hc,sub_neg_eq_add]
  dsimp only
  rw [he,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hc,
    smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hc]
  exact h

end Q484.Signed

