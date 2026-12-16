import Q484.Upper.PolyJoint
import Q484.Upper.PolyAssemblyDegree

namespace Q484.PositiveSection
open Q484.Upper
open Q484.Local NumberField MvPolynomial

theorem movingAssemblyJoint {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y (MvPolynomial V F))
    (n : ℕ) {degree : ℕ} {H : ℝ}
    (hd : ∀ l, left l = true → ∀ r i j, (U (l,r) i j).totalDegree ≤ degree)
    (hm : ∀ l, left l = false → ∀ i j, (mask l i j).totalDegree ≤ Fintype.card R * degree)
    (hA : jointEnvelope (fun z =>
      (∃ l, left l = true ∧ ∃ r i j e, (U (l,r) i j).coeff e = z) ∨
      (∃ l, left l = false ∧ ∃ i j e, (mask l i j).coeff e = z)) H) :
    jointEnvelope (fun z => ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (fusedLetter left key row U mask)).prod i j).coeff e = z)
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
  refine polyJoint (fusedLetter left key row U mask) n
    (D := Fintype.card R * degree) (H := N * (H + Real.log B)) ?_ ?_
  · intro l i j
    cases hl : left l with
    | false => simpa [fusedLetter, hl] using hm l hl i j
    | true =>
      by_cases hk : key i = key j
      · simp only [fusedLetter, Matrix.of_apply, hl, if_true, if_pos hk]
        exact polyTensorDegree (fun r => U (l,r) (row i r) (row j r))
          (fun r => hd l hl r (row i r) (row j r))
      · simp [fusedLetter, hl, hk]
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
      simp only [fusedLetter, Matrix.of_apply, hl, Bool.false_eq_true, if_false]
      exact (hfin v _ (Or.inr ⟨l,hl,i,j,e,rfl⟩)).trans hw
    | true =>
      by_cases hk : key i = key j
      · simp only [fusedLetter, Matrix.of_apply, hl, if_true, if_pos hk]
        refine (polyTensorFinite v (fun r => U (l,r) (row i r) (row j r)) hv
          (fun r d => hfin v _ (Or.inl ⟨l,hl,r,row i r,row j r,d,rfl⟩)) e).trans ?_
        exact pow_le_pow_right₀ hv hR
      · simpa [fusedLetter, hl, hk] using hz
  · rintro v _ ⟨l,i,j,e,rfl⟩
    have hv : 1 ≤ Real.exp (a v) := by simpa using Real.exp_le_exp.mpr (ha v)
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hB)]
    have hw : Real.exp (a v) ≤ (B * Real.exp (a v)) ^ N := by
      refine (le_mul_of_one_le_left (Real.exp_pos _).le hB).trans ?_
      simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB hv) hN
    have hz := zero_le_one.trans (hv.trans hw)
    cases hl : left l with
    | false =>
      simp only [fusedLetter, Matrix.of_apply, hl, Bool.false_eq_true, if_false]
      exact (harch v _ (Or.inr ⟨l,hl,i,j,e,rfl⟩)).trans hw
    | true =>
      by_cases hk : key i = key j
      · simp only [fusedLetter, Matrix.of_apply, hl, if_true, if_pos hk]
        refine (polyTensorArch v (fun r => U (l,r) (row i r) (row j r)) hv
          (fun r => hd l hl r (row i r) (row j r))
          (fun r d => harch v _ (Or.inl ⟨l,hl,r,row i r,row j r,d,rfl⟩)) e).trans ?_
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB hv) hR
      · simpa [fusedLetter, hl, hk] using hz
  · intro s
    rw [polyJointCost]
    exact mul_le_mul_of_nonneg_left (add_le_add (hcost s) le_rfl) (Nat.cast_nonneg _)

theorem movingFamilyJoint {P Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : P → Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y (MvPolynomial V F))
    (n : ℕ) {degree : ℕ} {H : ℝ}
    (hd : ∀ v l, left l = true → ∀ r i j, (U v (l,r) i j).totalDegree ≤ degree)
    (hm : ∀ l, left l = false → ∀ i j, (mask l i j).totalDegree ≤ Fintype.card R * degree)
    (hA : jointEnvelope (fun z =>
      (∃ v l, left l = true ∧ ∃ r i j e, (U v (l,r) i j).coeff e = z) ∨
      (∃ l, left l = false ∧ ∃ i j e, (mask l i j).coeff e = z)) H) :
    jointEnvelope (fun z => ∃ v : P, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (fusedLetter left key row (U v) mask)).prod i j).coeff e = z)
      (n * ((max 1 (Fintype.card R) : ℕ) *
        (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card Y : ℝ) *
          (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V))) := by
  classical
  let letter : P × Ξ → Matrix Y Y (MvPolynomial V F) :=
    fusedLetter (fun x : P × Ξ => left x.2) key row
      (fun x => U x.1.1 (x.1.2,x.2)) (fun x => mask x.2)
  have h := movingAssemblyJoint (fun x : P × Ξ => left x.2) key row
    (fun x => U x.1.1 (x.1.2,x.2)) (fun x => mask x.2) n
    (degree := degree) (H := H) (fun x => hd x.1 x.2) (fun x => hm x.2) (by
      obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hA
      refine ⟨f,a,hf,ha,?_,?_,hcost⟩
      · rintro w z (⟨x,hx,r,i,j,e,he⟩ | ⟨x,hx,i,j,e,he⟩)
        · exact hfin w z (Or.inl ⟨x.1,x.2,hx,r,i,j,e,he⟩)
        · exact hfin w z (Or.inr ⟨x.2,hx,i,j,e,he⟩)
      · rintro w z (⟨x,hx,r,i,j,e,he⟩ | ⟨x,hx,i,j,e,he⟩)
        · exact harch w z (Or.inl ⟨x.1,x.2,hx,r,i,j,e,he⟩)
        · exact harch w z (Or.inr ⟨x.2,hx,i,j,e,he⟩))
  have hmap (v : P) (L : List Ξ) :
      (L.map (Prod.mk v)).map letter = L.map (fusedLetter left key row (U v) mask) := by
    rw [List.map_map]
    rfl
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := h
  refine ⟨f,a,hf,ha,?_,?_,hcost⟩
  · rintro w z ⟨v,L,hL,i,j,e,he⟩
    refine hfin w z ⟨L.map (Prod.mk v), by simpa using hL, i,j,e,?_⟩
    change (((L.map (Prod.mk v)).map letter).prod i j).coeff e = z
    rw [hmap]
    exact he
  · rintro w z ⟨v,L,hL,i,j,e,he⟩
    refine harch w z ⟨L.map (Prod.mk v), by simpa using hL, i,j,e,?_⟩
    change (((L.map (Prod.mk v)).map letter).prod i j).coeff e = z
    rw [hmap]
    exact he


#print axioms movingFamilyJoint
end Q484.PositiveSection
