import Mathlib

namespace Q484.Mixed
open MvPolynomial
noncomputable section

variable {I F : Type*} [Fintype I] [Field F]

def expLayer (a : F) (u : I → ℤ) (n : ℕ) : MvPolynomial I F :=
  (C a * ∑ i, C (u i : F) * X i) ^ n * C ((n.factorial : F)⁻¹)

/-- Exponential of the linear form attached to an integral character,
retaining precisely the orders strictly below n. -/
def expJet (u : I → ℤ) (a : F) (n : ℕ) : MvPolynomial I F :=
  ∑ k ∈ Finset.range n, expLayer a u k

theorem expLayer_degree (a : F) (u : I → ℤ) (n : ℕ) :
    (expLayer a u n).totalDegree ≤ n := by
  let p : MvPolynomial I F := C a * ∑ i, C (u i : F) * X i
  have hp : p.totalDegree ≤ 1 := by
    unfold p
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, totalDegree_X]
  have hpow (k : ℕ) : (p ^ k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih hp)
  unfold expLayer
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, add_zero]
  exact hpow n

theorem expLayer_eval {L : Type*} [Field L] [Algebra F L]
    (a : F) (u : I → ℤ) (n : ℕ) (x : I → L) :
    eval x (MvPolynomial.map (algebraMap F L) (expLayer a u n)) =
      (algebraMap F L a * ∑ i, (u i : L) * x i) ^ n / (n.factorial : L) := by
  simp only [expLayer, map_sum, map_mul, map_pow, map_C, map_X, eval_C, eval_X,
    map_intCast, map_inv₀, map_natCast, div_eq_mul_inv]

theorem expJet_degree_sub_one (u : I → ℤ) (a : F) (n : ℕ) :
    (expJet u a n).totalDegree ≤ n - 1 := by
  unfold expJet
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  have hkn := Finset.mem_range.mp hk
  exact (expLayer_degree a u k).trans (by omega)

theorem expJet_degree (u : I → ℤ) (a : F) (n : ℕ) :
    (expJet u a n).totalDegree ≤ n :=
  (expJet_degree_sub_one u a n).trans (Nat.sub_le _ _)

theorem expJet_aeval {L : Type*} [Field L] [Algebra F L]
    (u : I → ℤ) (a : F) (n : ℕ) (x : I → L) :
    aeval x (expJet u a n) =
      ∑ k ∈ Finset.range n, (algebraMap F L a * ∑ i, (u i : L) * x i) ^ k /
        (k.factorial : L) := by
  simp only [expJet, expLayer, map_sum, map_mul, map_pow, aeval_C, aeval_X, map_intCast,
    map_inv₀, map_natCast, div_eq_mul_inv]

end
end Q484.Mixed
