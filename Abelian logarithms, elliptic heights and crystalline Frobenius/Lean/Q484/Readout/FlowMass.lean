import Q484.Smooth.SimplexMass
import Q484.Readout.DirectionalJet

namespace Q484.Readout
open MvPolynomial Q484.Smooth

variable {ρ K : Type*} [Fintype ρ] [Field K] {n k D : ℕ} {B : ℝ}

theorem flowDegree_partial (j : ρ) (p : MvPolynomial ρ K) :
    (pderiv j p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change (d - Finsupp.single j 1).sum (fun _ v => v) ≤ d.sum (fun _ v => v)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun i _ => by simp

omit [Fintype ρ] in theorem flowMass_partial (σ : K →+* ℂ) (j : ρ) (p : MvPolynomial ρ K) :
    simplexMass (MvPolynomial.map σ (pderiv j p)) ≤
      (p.totalDegree : ℝ) * simplexMass (MvPolynomial.map σ p) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => unfold simplexMass; rw [support_map_of_injective p σ.injective, Finset.mul_sum]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [pderiv_monomial, map_monomial, coeff_map]
  refine (simplexMass_monomial _ _).trans ?_
  have h : d j ≤ p.totalDegree := (le_degreeOf_of_mem_support j hd).trans (degreeOf_le_totalDegree p j)
  rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right
    (show (d j : ℝ) ≤ p.totalDegree by exact_mod_cast h) (norm_nonneg (σ (p.coeff d)))

theorem flowMass_step (σ : K →+* ℂ) (P : ρ → MvPolynomial ρ K) (hB : 0 ≤ B)
    (hP : ∀ j, simplexMass (MvPolynomial.map σ (P j)) ≤ B) (p : MvPolynomial ρ K) :
    simplexMass (MvPolynomial.map σ (∑ j, P j * pderiv j p)) ≤
      Fintype.card ρ * B * p.totalDegree * simplexMass (MvPolynomial.map σ p) := by
  rw [map_sum]
  refine (simplexMass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _j : ρ, B * (p.totalDegree * simplexMass (MvPolynomial.map σ p)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_mul]
      exact (simplexMass_mul _ _).trans
        (mul_le_mul (hP j) (flowMass_partial σ j p) (simplexMass_nonneg _) hB)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem flowMass_word (σ : K →+* ℂ) (P : Fin n → ρ → MvPolynomial ρ K) (hB : 0 ≤ B)
    (hP : ∀ i j, simplexMass (MvPolynomial.map σ (P i j)) ≤ B)
    (hD : ∀ i j, (P i j).totalDegree ≤ D) (j : ρ) (a : Fin k → Fin n) :
    let p := wordDeriv (fun i p => ∑ j, P i j * pderiv j p) a (X j)
    p.totalDegree ≤ 1 + k*D ∧ simplexMass (MvPolynomial.map σ p) ≤
      ((Fintype.card ρ : ℝ)*B*((D : ℝ)+1))^k * k.factorial := by
  induction k with
  | zero => simpa [wordDeriv] using simplexMass_X j
  | succ k ih =>
    obtain ⟨hd, hm⟩ := ih (Fin.init a)
    rw [← Fin.snoc_init_self a, wordDeriv_snoc]
    constructor
    · apply totalDegree_finsetSum_le
      intro l _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hD _ l) (flowDegree_partial _ _ |>.trans hd)).trans ?_)
      rw [Nat.succ_mul]
      omega
    · refine (flowMass_step σ _ hB (hP _) _).trans ?_
      have hd' := Nat.cast_le (α := ℝ) |>.mpr hd
      push_cast at hd'
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd'.trans
        (show 1 + (k : ℝ)*D ≤ (D+1 : ℝ)*(k+1) by nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) D])) (by positivity)) hm (simplexMass_nonneg _) (by positivity)).trans ?_
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      exact le_of_eq (by ring)

end Q484.Readout

