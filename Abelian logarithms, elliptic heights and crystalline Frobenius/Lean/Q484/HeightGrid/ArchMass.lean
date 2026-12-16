import Q484.HeightGrid.MassBounds
import Q484.HeightGrid.InverseBound

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section

def globalMass {T : Type} (s : Finset T) (m : T → ℝ) : ℝ :=
  (insert 0 (s.image m)).max' ⟨0, Finset.mem_insert_self _ _⟩

theorem globalMass_nonneg {T : Type} (s : Finset T) (m : T → ℝ) :
    0 ≤ globalMass s m :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem globalMass_le_max {T : Type} {s : Finset T} (m : T → ℝ) {i : T} (hi : i ∈ s) :
    m i ≤ globalMass s m :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m hi))

variable {F V I J X Y : Type} [Field F] [CharZero F]

theorem nodeMass_pos₀ (σ : F →ₐ[ℚ] ℂ) (L : ℕ) (P : MvPolynomial V F) :
    0 ≤ nodeMass σ L P := by
  unfold nodeMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem nodeMass_scale (σ : F →ₐ[ℚ] ℂ) (L : ℕ) (hL : 1 ≤ L)
    (P : MvPolynomial V F) {b : ℕ} (hp : P.totalDegree ≤ b) :
    nodeMass σ L P ≤ nodeMass σ 1 P * (L : ℝ)^b := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  unfold nodeMass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  simp only [Nat.cast_one, one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl ((le_totalDegree he).trans hp)) (norm_nonneg _)

variable [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (U : Matrix (Fin 2) (Fin 2) ℂ)
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]
  (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)

def jetBudget (L b : ℕ) : ℝ :=
  globalMass (s ×ˢ (Finset.univ : Finset ((F →ₐ[ℚ] ℂ) × X × Y)))
    (fun p => ∑ w, nodeMass p.2.1 1 (P p.1 p.2.2.1 p.2.2.2 w)) * (L : ℝ)^b

def archBudget (L b : ℕ) : ℝ :=
  jetBudget r s P L b * (globalMass (Finset.univ : Finset ((F →ₐ[ℚ] ℂ) × Word I J r))
    (fun p => nodeMass p.1 1 (coefficients row col r f a F p.2)) *
      (L : ℝ) ^ fixedDegree row col r f a)

def frameDegree : ℕ :=
  (Finset.univ : Finset (Col I J × Col I J)).sup
    (fun p => ((shearPoly row col).adjugate p.1 p.2).totalDegree)

def frameBudget (L : ℕ) : ℝ :=
  globalMass (Finset.univ : Finset (Col I J × Col I J))
    (fun p => ∑ k, nodeMass (Algebra.ofId ℚ ℂ) 1 ((shearPoly row col).adjugate p.1 k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k p.2‖) * (L : ℝ)^frameDegree row col

theorem frameBudget_nonneg (L : ℕ) : 0 ≤ frameBudget row col U L :=
  mul_nonneg (globalMass_nonneg _ _) (by positivity)

theorem archBudget_nonneg (L b : ℕ) : 0 ≤ archBudget row col r f a s P L b :=
  mul_nonneg (mul_nonneg (globalMass_nonneg _ _) (by positivity))
    (mul_nonneg (globalMass_nonneg _ _) (by positivity))

theorem frameBudget_bound (L : ℕ) (hL : 1 ≤ L) (i j : Col I J) :
    ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate i k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k j‖ ≤ frameBudget row col U L := by
  unfold frameBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (globalMass_le_max _ (Finset.mem_univ (i,j))) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_right_comm _ ‖_‖]
  exact mul_le_mul_of_nonneg_right (nodeMass_scale _ L hL _
    (Finset.le_sup (f := fun p : Col I J × Col I J =>
      ((shearPoly row col).adjugate p.1 p.2).totalDegree) (Finset.mem_univ (i,k)))) (norm_nonneg _)

end
end Q484.HeightGrid
