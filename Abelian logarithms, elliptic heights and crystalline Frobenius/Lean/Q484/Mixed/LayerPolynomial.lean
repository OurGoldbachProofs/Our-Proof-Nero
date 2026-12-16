import Q484.Mixed.AbelianLayer

namespace Q484.Mixed
open MvPolynomial
noncomputable section

variable {F L : Type} [Field F] [NontriviallyNormedField L] {d : ℕ}

/-- The homogeneous layer with the scalar already inserted in each variable. -/
def layerPolynomial (B : (Fin d → ℕ) → F) (q : F) (h : ℕ) :
    MvPolynomial (Fin d) F :=
  letI := degreeFiberFintype d h
  ∑ m : degreeFiber d h, C (B m.val) * ∏ i, (C q * X i) ^ m.val i

theorem layerPolynomial_degree (B : (Fin d → ℕ) → F) (q : F) (h : ℕ) :
    (layerPolynomial B q h).totalDegree ≤ h := by
  letI := degreeFiberFintype d h
  unfold layerPolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (show (∑ i, m.val i) = h from m.property).le
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  have hx : (C q * X i : MvPolynomial (Fin d) F).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  exact (Nat.mul_le_mul_left (m.val i) hx).trans_eq (Nat.mul_one _)

theorem layerPolynomial_eval (σ : F →+* L) (B : (Fin d → ℕ) → F) (q : F)
    (v : Fin d → L) (h : ℕ) :
    eval v (MvPolynomial.map σ (layerPolynomial B q h)) =
      abelianLayer (fun m => σ (B m)) (σ q • v) h := by
  letI := degreeFiberFintype d h
  unfold abelianLayer
  rw [tsum_fintype]
  simp only [layerPolynomial, map_sum, map_mul, map_prod, map_pow, map_C, map_X,
    eval_C, eval_X, Pi.smul_apply, smul_eq_mul]

theorem abelianLayer_descent (σ : F →+* L) (B : (Fin d → ℕ) → F) (q : F)
    {b : (Fin d → ℕ) → L} {t : L} (hb : ∀ m, b m = σ (B m)) (ht : t = σ q)
    (v : Fin d → L) :
    ∃ P : ℕ → MvPolynomial (Fin d) F, (∀ h, (P h).totalDegree ≤ h) ∧
      ∀ h, eval v (MvPolynomial.map σ (P h)) = abelianLayer b (t • v) h := by
  rw [funext hb, ht]
  exact ⟨layerPolynomial B q, layerPolynomial_degree B q, layerPolynomial_eval σ B q v⟩

end
end Q484.Mixed
