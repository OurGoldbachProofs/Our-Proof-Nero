import Q484.Local.NumberFieldHeight
import Q484.Local.BoundedReplacement

namespace Q484.Local
open NumberField Module MvPolynomial

variable {K I T : Type*} [Field K] [NumberField K] [Fintype I]

noncomputable def coefficientCost (s : Finset (FinitePlace K))
    (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) : ℝ :=
  (∑ v ∈ s, f v / finrank ℚ K) +
    ∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * a v

private theorem finite_sum_cost (v : FinitePlace K) (f : I → K) (B : ℝ)
    (h : ∀ i, v (f i) ≤ Real.exp B) :
    v (∑ i, f i) ≤ Real.exp B := by
  classical
  suffices ∀ S : Finset I, v (∑ i ∈ S, f i) ≤ Real.exp B from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (Real.exp_pos B).le
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max v _ _).trans (max_le (h i) ih)

/-- At a finite place a single envelope controls every coefficient,
independently of the degree and the number of nonzero monomials. -/
theorem corrected_coeff_finite (v : FinitePlace K)
    (P : Matrix I I (MvPolynomial T K)) (U L : Matrix I I K)
    {p u l : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (hP : ∀ i j d, v ((P i j).coeff d) ≤ Real.exp p)
    (hU : ∀ i j, v (U i j) ≤ Real.exp u)
    (hL : ∀ i j, v (L i j) ≤ Real.exp l) (i j : I) (d : T →₀ ℕ) :
    v (((P * U.map (C : K →+* MvPolynomial T K) + L.map (C : K →+* MvPolynomial T K) : Matrix I I (MvPolynomial T K)) i j).coeff d) ≤ Real.exp (p + u + l) := by
  classical
  have hmul (q : MvPolynomial T K) (z : K) : (q * C z).coeff d = q.coeff d * z := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  have hadd (q r : MvPolynomial T K) : (q + r).coeff d = q.coeff d + r.coeff d := rfl
  rw [hadd, MvPolynomial.coeff_sum, coeff_C]
  simp only [hmul]
  refine (map_add_le_max v _ _).trans (max_le ?_ ?_)
  · apply finite_sum_cost
    intro k
    rw [map_mul]
    refine (mul_le_mul (hP i k d) (hU k j) (NonnegHomClass.apply_nonneg v _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hl)
  · split
    · exact (hL i j).trans (Real.exp_le_exp.mpr (by linarith))
    · rw [map_zero]
      exact (Real.exp_pos _).le

theorem corrected_coeff_arch (σ : K →+* ℂ)
    (P : Matrix I I (MvPolynomial T K)) (U L : Matrix I I K)
    {p u l : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (hP : ∀ i j d, ‖σ ((P i j).coeff d)‖ ≤ Real.exp p)
    (hU : ∀ i j, ‖σ (U i j)‖ ≤ Real.exp u)
    (hL : ∀ i j, ‖σ (L i j)‖ ≤ Real.exp l) (i j : I) (d : T →₀ ℕ) :
    ‖σ (((P * U.map (C : K →+* MvPolynomial T K) + L.map (C : K →+* MvPolynomial T K) : Matrix I I (MvPolynomial T K)) i j).coeff d)‖ ≤
      Real.exp (p + u + l + Real.log ((Fintype.card I : ℝ) + 1)) := by
  classical
  have hmul (q : MvPolynomial T K) (z : K) : (q * C z).coeff d = q.coeff d * z := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  have hadd (q r : MvPolynomial T K) : (q + r).coeff d = q.coeff d + r.coeff d := rfl
  rw [hadd, MvPolynomial.coeff_sum, coeff_C]
  simp only [hmul, map_add, map_sum, map_mul]
  rw [Real.exp_add, Real.exp_log (by positivity), mul_add, mul_one, mul_comm _ (Fintype.card I : ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have h (k : I) : ‖σ ((P i k).coeff d) * σ (U k j)‖ ≤ Real.exp (p + u + l) := by
      rw [norm_mul]
      refine (mul_le_mul (hP i k d) (hU k j) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hl)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  · split
    · exact (hL i j).trans (Real.exp_le_exp.mpr (by linarith))
    · simpa using (Real.exp_pos (p + u + l)).le

theorem coefficientCost_add (s : Finset (FinitePlace K))
    (f g : FinitePlace K → ℝ) (a b : InfinitePlace K → ℝ) :
    coefficientCost s (fun v => f v + g v) (fun v => a v + b v) =
      coefficientCost s f a + coefficientCost s g b := by
  simp only [coefficientCost, add_div, mul_add, Finset.sum_add_distrib]
  ring

theorem coefficientCost_output (s : Finset (FinitePlace K))
    (p u l : FinitePlace K → ℝ) (a b c : InfinitePlace K → ℝ) (n : ℕ) :
    coefficientCost s (fun v => p v + u v + l v)
      (fun v => a v + b v + c v + Real.log ((n : ℝ) + 1)) =
      coefficientCost s p a + coefficientCost s u b + coefficientCost s l c +
        Real.log ((n : ℝ) + 1) := by
  rw [← coefficientCost_add, ← coefficientCost_add]
  simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    infinite_weight_normalized, one_mul, add_assoc]

/-- All finite partial sums are bounded, so the witness controls every
coefficient at once without first choosing the monomial supports. -/
def jointEnvelope (family : K → Prop) (H : ℝ) : Prop :=
  ∃ (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ),
    (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
    (∀ (v : FinitePlace K) x, family x → v x ≤ Real.exp (f v)) ∧
    (∀ (v : InfinitePlace K) x, family x → ‖v.embedding x‖ ≤ Real.exp (a v)) ∧
    ∀ s, coefficientCost s f a ≤ H

theorem joint_output_coefficients
    (P : Matrix I I (MvPolynomial T K)) (U L : Matrix I I K)
    (H G R : ℝ)
    (hP : jointEnvelope (K := K) (fun x => ∃ i j d, (P i j).coeff d = x) H)
    (hU : jointEnvelope (K := K) (fun x => ∃ i j, U i j = x) G)
    (hL : jointEnvelope (K := K) (fun x => ∃ i j, L i j = x) R) :
    jointEnvelope (K := K) (fun x => ∃ i j d, ((P * U.map (C : K →+* MvPolynomial T K) + L.map (C : K →+* MvPolynomial T K) : Matrix I I (MvPolynomial T K)) i j).coeff d = x)
      (H + G + R + Real.log ((Fintype.card I : ℝ) + 1)) := by
  obtain ⟨p,a,hp,ha,pf,pa,pc⟩ := hP
  obtain ⟨u,b,hu,hb,uf,ua,uc⟩ := hU
  obtain ⟨l,c,hl,hc,lf,la,lc⟩ := hL
  refine ⟨fun v => p v + u v + l v,
    fun v => a v + b v + c v + Real.log ((Fintype.card I : ℝ) + 1),
    fun v => add_nonneg (add_nonneg (hp v) (hu v)) (hl v),
    fun v => add_nonneg (add_nonneg (add_nonneg (ha v) (hb v)) (hc v))
      (Real.log_nonneg (by simp)), ?_, ?_, ?_⟩
  · rintro v _ ⟨i,j,d,rfl⟩
    exact corrected_coeff_finite v P U L (hp v) (hu v) (hl v)
      (fun i j d => pf v _ ⟨i,j,d,rfl⟩) (fun i j => uf v _ ⟨i,j,rfl⟩)
      (fun i j => lf v _ ⟨i,j,rfl⟩) i j d
  · rintro v _ ⟨i,j,d,rfl⟩
    exact corrected_coeff_arch v.embedding P U L (ha v) (hb v) (hc v)
      (fun i j d => pa v _ ⟨i,j,d,rfl⟩) (fun i j => ua v _ ⟨i,j,rfl⟩)
      (fun i j => la v _ ⟨i,j,rfl⟩) i j d
  · intro s
    rw [coefficientCost_output]
    exact add_le_add (add_le_add (add_le_add (pc s) (uc s)) (lc s)) le_rfl

end Q484.Local




