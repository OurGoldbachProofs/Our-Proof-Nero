import Q484.Readout.NodeDerivativePolynomial
import Q484.Readout.FlowLift
import Q484.Readout.FlowMass
import Q484.Readout.NodeDiscPoly

namespace Q484.Readout
open MvPolynomial Q484.Smooth Q484.Local
noncomputable section

set_option maxHeartbeats 1800000
variable {F I : Type} [Field F] [Fintype I] {n d Q A : ℕ} {B M : ℝ}
  (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
  (q : MvPolynomial I F) (ψ : F →+* ℂ)
  (hB : 0 ≤ B) (hM : ∀ i j, simplexMass (MvPolynomial.map ψ (D i (X j))) ≤ B)
  (hD : ∀ i j, (D i (X j)).totalDegree ≤ d)
  (hq : simplexMass (MvPolynomial.map ψ q) ≤ M) (hQ : q.totalDegree ≤ Q)

include hB hM hD hq hQ in
private theorem nodeWordBound {k : ℕ} (a : Fin k → Fin n) :
    let p := wordDeriv (fun i => D i) a q
    p.totalDegree ≤ Q + k*d ∧ simplexMass (MvPolynomial.map ψ p) ≤
      ((Fintype.card I : ℝ) * B * ((Q : ℝ) + d)) ^ k * k.factorial * M := by
  have hM0 := (simplexMass_nonneg _).trans hq
  have he (i : Fin n) (p : MvPolynomial I F) :
      D i p = ∑ j, D i (X j) * pderiv j p := by
    simpa only [aeval_X_left, AlgHom.id_apply] using
      flowLift_step (X : I → MvPolynomial I F) (D i) (fun j => D i (X j))
        (fun j => by rw [aeval_X_left, AlgHom.id_apply]) p
  induction k with
  | zero => simpa [wordDeriv] using And.intro hQ hq
  | succ k ih =>
    obtain ⟨hd,hm⟩ := ih (Fin.init a)
    rw [← Fin.snoc_init_self a, wordDeriv_snoc, he]
    constructor
    · apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hD _ j)
        ((flowDegree_partial _ _).trans hd)).trans ?_)
      rw [Nat.succ_mul]
      omega
    · refine (flowMass_step ψ _ hB (hM _) _).trans ?_
      have hd' := (Nat.cast_le (α := ℝ)).mpr hd
      push_cast at hd'
      have ht : (Q : ℝ) + k * (d : ℝ) ≤ (Q + (d : ℝ)) * (k + 1 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d, mul_nonneg
          (Nat.cast_nonneg (α := ℝ) Q) (Nat.cast_nonneg (α := ℝ) k)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd'.trans ht) (by positivity))
        hm (simplexMass_nonneg _) (by positivity)).trans ?_
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      exact le_of_eq (by ring)

include hB hM hD hq hQ in
theorem nodeDerivativeBound (a : Fin n → ℕ) (ha : a ∈ discIndices n A) :
    (nodeDerivativePolynomial D q a).totalDegree ≤ Q + A*d ∧
    (∑ j ∈ (nodeDerivativePolynomial D q a).support,
      ‖ψ ((nodeDerivativePolynomial D q a).coeff j)‖) ≤
      (1 + (n : ℝ) * (Fintype.card I * B * ((Q : ℝ) + d))) ^ A * M := by
  classical
  let k := ∑ i, a i
  let L := (Fintype.card I : ℝ) * B * ((Q : ℝ) + d)
  have hL : 0 ≤ L := by unfold L; positivity
  have hM0 := (simplexMass_nonneg _).trans hq
  have hk : k ≤ A := (mem_discIndices _ _ _).mp ha
  have hh := nodeWordBound D q ψ hB hM hD hq hQ (k := k)
  constructor
  · unfold nodeDerivativePolynomial wordCoefficient
    apply totalDegree_finsetSum_le
    intro u _
    split
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hh u).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
    · simp
  · have he (p : MvPolynomial I F) : simplexMass (MvPolynomial.map ψ p) =
        ∑ j ∈ p.support, ‖ψ (p.coeff j)‖ := by
      simp only [simplexMass, support_map_of_injective p ψ.injective, coeff_map]
    rw [← he, nodeDerivativePolynomial, wordCoefficient, map_sum]
    refine (simplexMass_sum _ _).trans ?_
    calc
      _ ≤ ∑ _u : Fin k → Fin n, L^k * M := by
        refine Finset.sum_le_sum fun u _ => ?_
        split
        · rw [map_mul, map_C]
          refine (simplexMass_mul _ _).trans ((mul_le_mul (simplexMass_C _) (hh u).2
            (simplexMass_nonneg _) (norm_nonneg _)).trans ?_)
          rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
          change (k.factorial : ℝ)⁻¹ * (L ^ k * k.factorial * M) ≤ L ^ k * M
          have hp : (k.factorial : ℝ) ≠ 0 := by positivity
          exact le_of_eq (by field_simp)
        · rw [map_zero]
          simpa [simplexMass] using (show 0 ≤ L^k * M by positivity)
      _ = ((n : ℝ) * L)^k * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow (n : ℝ) L]
        exact (mul_assoc _ _ _).symm
      _ ≤ (1 + (n : ℝ) * L)^A * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        exact (pow_le_pow_left₀ (show 0 ≤ (n : ℝ) * L by positivity) (le_add_of_nonneg_left zero_le_one) k).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk)

end
end Q484.Readout




