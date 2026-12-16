import Q484.Upper.PolyJoint
import Q484.Upper.PolyAssemblyDegree

namespace Q484.Upper
open Q484.Local NumberField MvPolynomial

theorem polyAssemblyJoint {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (n : ℕ) {degree : ℕ} {H : ℝ}
    (hd : ∀ l, left l = true → ∀ r i j, (U (l,r) i j).totalDegree ≤ degree)
    (hA : jointEnvelope (fun z =>
      (∃ l, left l = true ∧ ∃ r i j e, (U (l,r) i j).coeff e = z) ∨
      (∃ l, left l = false ∧ ∃ i j, mask l i j = z)) H) :
    jointEnvelope (fun z => ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (polyAssembly left key row U mask)).prod i j).coeff e = z)
      (n * ((max 1 (Fintype.card R) : ℕ) *
        (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card Y : ℝ) *
          (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V))) := by
  classical
  let N := max 1 (Fintype.card R)
  let B := ((degree : ℝ)+1)^Fintype.card V
  have hB : 1 ≤ B := one_le_pow₀ (by simp)
  have hN : 1 ≤ N := le_max_left _ _
  have hR : Fintype.card R ≤ N := le_max_right _ _
  refine polyJoint (polyAssembly left key row U mask) n
    (D := Fintype.card R * degree) (H := N * (H + Real.log B)) ?_ ?_
  · intro l i j
    simpa using polyAssemblyDegree left key row U mask [l] (fun x _ => hd x) i j
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hA
  refine ⟨fun v => N * f v, fun v => N * (Real.log B + a v),
    fun v => mul_nonneg (Nat.cast_nonneg _) (hf v),
    fun v => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.log_nonneg hB) (ha v)),
    ?_, ?_, ?_⟩
  · rintro v _ ⟨l,i,j,e,rfl⟩
    have hv : 1 ≤ Real.exp (f v) := by simpa using Real.exp_le_exp.mpr (hf v)
    rw [Real.exp_nat_mul]
    have hw : Real.exp (f v) ≤ (Real.exp (f v)) ^ N := by
      simpa using pow_le_pow_right₀ hv hN
    have hz := zero_le_one.trans (hv.trans hw)
    cases hl : left l with
    | false =>
      simp only [polyAssembly, fusedLetter, Matrix.of_apply, hl, Bool.false_eq_true,
        if_false, Matrix.map_apply, coeff_C]
      split
      · exact (hfin v _ (Or.inr ⟨l,hl,i,j,rfl⟩)).trans hw
      · simpa using hz
    | true =>
      by_cases hk : key i = key j
      · simp only [polyAssembly, fusedLetter, Matrix.of_apply, hl, if_true, if_pos hk]
        refine (polyTensorFinite v (fun r => U (l,r) (row i r) (row j r)) hv
          (fun r d => hfin v _ (Or.inl ⟨l,hl,r,row i r,row j r,d,rfl⟩)) e).trans ?_
        exact pow_le_pow_right₀ hv hR
      · simpa [polyAssembly, fusedLetter, hl, hk] using hz
  · rintro v _ ⟨l,i,j,e,rfl⟩
    have hv : 1 ≤ Real.exp (a v) := by simpa using Real.exp_le_exp.mpr (ha v)
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hB)]
    have hw : Real.exp (a v) ≤ (B * Real.exp (a v)) ^ N := by
      refine (le_mul_of_one_le_left (Real.exp_pos _).le hB).trans ?_
      simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB hv) hN
    have hz := zero_le_one.trans (hv.trans hw)
    cases hl : left l with
    | false =>
      simp only [polyAssembly, fusedLetter, Matrix.of_apply, hl, Bool.false_eq_true,
        if_false, Matrix.map_apply, coeff_C]
      split
      · exact (harch v _ (Or.inr ⟨l,hl,i,j,rfl⟩)).trans hw
      · simpa using hz
    | true =>
      by_cases hk : key i = key j
      · simp only [polyAssembly, fusedLetter, Matrix.of_apply, hl, if_true, if_pos hk]
        refine (polyTensorArch v (fun r => U (l,r) (row i r) (row j r)) hv
          (fun r => hd l hl r (row i r) (row j r))
          (fun r d => harch v _ (Or.inl ⟨l,hl,r,row i r,row j r,d,rfl⟩)) e).trans ?_
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB hv) hR
      · simpa [polyAssembly, fusedLetter, hl, hk] using hz
  · intro s
    rw [polyJointCost]
    exact mul_le_mul_of_nonneg_left (add_le_add (hcost s) le_rfl) (Nat.cast_nonneg _)

end Q484.Upper
