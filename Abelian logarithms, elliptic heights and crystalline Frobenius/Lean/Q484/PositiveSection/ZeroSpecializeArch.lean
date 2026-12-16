import Q484.PositiveSection.ZeroSpecialize
import Q484.Smooth.SimplexMass
import Q484.Tensor.Joint

namespace Q484.PositiveSection
open Q484.Smooth MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {n : ℕ} {F : Type} [Field F] (ψ : F →+* ℂ)
    (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)

theorem zeroSpecializeMass :
    simplexMass (MvPolynomial.map ψ (zeroSpecialize p)) ≤ simplexMass (MvPolynomial.map ψ p) := by
  rw [zeroSpecialize_sum, map_sum]
  refine (simplexMass_sum _ _).trans ?_
  conv_rhs =>
    unfold simplexMass
    rw [support_map_of_injective p ψ.injective]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.map_monomial, coeff_map]
  refine (simplexMass_monomial _ _).trans ?_
  split
  · exact le_rfl
  · rw [map_zero, norm_zero]
    exact norm_nonneg _

theorem zeroSpecializeCoeffMass (j : Fin n →₀ ℕ) :
    ‖ψ ((zeroSpecialize p).coeff j)‖ ≤ simplexMass (MvPolynomial.map ψ (zeroSpecialize p)) := by
  simpa only [Finset.sum_singleton, coeff_map] using
    simplexMass_partial (MvPolynomial.map ψ (zeroSpecialize p)) {j}

theorem zeroSpecializeMassCard (B : ℝ) (hp : ∀ m, ‖ψ (p.coeff m)‖ ≤ B) :
    simplexMass (MvPolynomial.map ψ (zeroSpecialize p)) ≤ (p.support.card : ℝ) * B := by
  refine (zeroSpecializeMass ψ p).trans ?_
  unfold simplexMass
  rw [support_map_of_injective p ψ.injective]
  simp only [coeff_map]
  refine (Finset.sum_le_sum (fun m _ => hp m)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem zeroSpecializeMassDegree (d : ℕ) (B : ℝ) (hd : p.totalDegree ≤ d)
    (hB : 0 ≤ B) (hp : ∀ m, ‖ψ (p.coeff m)‖ ≤ B) :
    simplexMass (MvPolynomial.map ψ (zeroSpecialize p)) ≤
      ((d:ℝ)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) * B :=
  (zeroSpecializeMassCard ψ p B hp).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Q484.Tensor.joint_support_card p hd) hB)

theorem zeroSpecializeArch (d : ℕ) (B : ℝ) (hd : p.totalDegree ≤ d)
    (hB : 0 ≤ B) (hp : ∀ m, ‖ψ (p.coeff m)‖ ≤ B) (j : Fin n →₀ ℕ) :
    ‖ψ ((zeroSpecialize p).coeff j)‖ ≤ ((d:ℝ)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) * B :=
  (zeroSpecializeCoeffMass ψ p j).trans (zeroSpecializeMassDegree ψ p d B hd hB hp)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroSpecializeArch
