import Q484.HeightGrid.MarkCombine
import Q484.HeightGrid.StationPolynomialInverse

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def cmGeometricJet {K : Type} [Field K] (P : Matrix X X K) (z : K) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), ((-z⁻¹) • P)^k * (z⁻¹ • (1 : Matrix X X K))

theorem cmGeometricJet_inverse {K : Type} [Field K] (P : Matrix X X K) (z : K) (n : ℕ)
    (hp : P^(n+1) = 0) (hz : z ≠ 0) :
    (z • (1 : Matrix X X K) + P) * cmGeometricJet P z n = 1 ∧
    cmGeometricJet P z n * (z • (1 : Matrix X X K) + P) = 1 := by
  let T := (-z⁻¹) • P
  have ht : T^(n+1) = 0 := by unfold T; rw [smul_pow, hp, smul_zero]
  have h : z⁻¹ • (z • (1 : Matrix X X K) + P) = -(T - 1) := by
    rw [smul_add, inv_smul_smul₀ hz, neg_sub]
    simp [T, sub_eq_add_neg]
  unfold cmGeometricJet
  rw [← Finset.sum_mul, Matrix.mul_smul, Matrix.mul_one]
  constructor
  · rw [Matrix.mul_smul, ← Matrix.smul_mul, h, neg_mul, mul_geom_sum, ht, zero_sub, neg_neg]
  · rw [Matrix.smul_mul, ← Matrix.mul_smul, h, mul_neg, geom_sum_mul, ht, zero_sub, neg_neg]

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem cmExpansion_neg {M : Matrix X X K}
    (h : MatrixExpansion c φ R base N factor cut d p A M) :
    MatrixExpansion c φ R base N factor cut d p A (-M) := by
  obtain ⟨T, P, hs, hn, hg, hd, hi⟩ := h
  let Q : X → X → MarkSeries I J F T := fun i j =>
    { P i j with jet := fun k t => -((P i j).jet k t) }
  have hl (i j : X) (k : ℕ) : (Q i j).layer c k = -((P i j).layer c k) := by
    simp only [Q, MarkSeries.layer, markedLayer, neg_mul, Finset.sum_neg_distrib]
  refine ⟨T, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa only [hl, map_neg, Matrix.neg_apply] using (hs i j).neg
  · intro i j k
    rw [hl, map_neg, norm_neg]
    exact hn i j k
  · intro i j k t ht
    simpa only [Q, map_neg, norm_neg] using hg i j k t ht
  · intro i j k hk t ht
    simpa only [Q, totalDegree_neg] using hd i j k hk t ht
  · intro i j k hk t ht
    obtain ⟨orders, l, u, v, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hi i j k hk t ht
    refine ⟨orders, l, u, v, h₁, h₂, h₃, h₄, h₅, ?_⟩
    simpa only [Q, MarkSeries.term, neg_mul] using h₆.neg

theorem cmGeometricJet_expansion (P : Matrix X X K) (z : K) (n : ℕ)
    (hP : MatrixExpansion c φ R base N factor cut d p A P)
    (hZ : MatrixExpansion c φ R base N factor cut e q B (z⁻¹ • (1 : Matrix X X K)))
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (n*(e+d)+e) (n*(q+p)+q)
      ((max 1 (B*A))^n*B) (cmGeometricJet P z n) := by
  have hT : MatrixExpansion c φ R base N factor cut (e+d) (q+p) (max 1 (B*A))
      ((-z⁻¹) • P) := by
    have h := cmExpansion_neg (hZ.mul hP hR hB hA)
    rw [Matrix.smul_mul, Matrix.one_mul, ← neg_smul] at h
    exact h.mono le_rfl le_rfl (le_max_right _ _)
  have pos : 1 ≤ max 1 (B*A) := le_max_left _ _
  have term (k : ℕ) : MatrixExpansion c φ R base N factor cut (k*(e+d)+e) (k*(q+p)+q)
      ((max 1 (B*A))^k*B) (((-z⁻¹) • P)^k * (z⁻¹ • (1 : Matrix X X K))) := by
    induction k with
    | zero => simpa using hZ
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, Nat.succ_mul, Nat.succ_mul,
        show k*(e+d)+(e+d)+e = e+d+(k*(e+d)+e) by omega,
        show k*(q+p)+(q+p)+q = q+p+(k*(q+p)+q) by omega, mul_assoc]
      exact hT.mul ih hR (zero_le_one.trans pos) (by positivity)
  unfold cmGeometricJet
  rw [← Finset.sum_attach]
  refine MatrixExpansion.sum _ ?_ (by positivity)
  intro k
  have hk : k.val ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp k.property)
  exact (term k.val).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pos hk) hB)

end Q484.Signed
