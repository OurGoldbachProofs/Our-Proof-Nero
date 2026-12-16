import Q484.Upper.Chain
import Q484.Upper.FactorData
import Q484.Spectral.SampleMass
import Q484.Spectral.SampleProjection
import Q484.Spectral.PolynomialStepDegree

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial Finset
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
variable {s d t : ℕ} {κ Ω : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]

def roundChain (M : (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (L : Matrix (EndIndex s d) κ ℂ) (R : Matrix κ (EndIndex s d) ℂ)
    (j : Entry s d) : ℂ :=
  (L * gaugeProduct (M (j.1 0)) s * R) (j.1 2, j.2 1) (j.1 1, j.2 0)

def roundPairs (A B : ℕ → Matrix κ κ ℂ) :
    ℕ → List (Matrix κ κ ℂ × Matrix κ κ ℂ)
  | 0 => []
  | n+1 => (A n, B n) :: roundPairs A B n

theorem roundPairs_spec (A B : ℕ → Matrix κ κ ℂ) (n : ℕ) :
    (roundPairs A B n).length = n ∧
    ((roundPairs A B n).map Prod.fst).prod = gaugeProduct A n ∧
    ((roundPairs A B n).map Prod.snd).prod = gaugeProduct B n ∧
    ∀ p ∈ roundPairs A B n, ∃ i < n, p = (A i, B i) := by
  induction n with
  | zero => simp [roundPairs, gaugeProduct]
  | succ n ih =>
    obtain ⟨hl, hf, hs, h⟩ := ih
    simp only [roundPairs, List.length_cons, hl, List.map_cons, List.prod_cons,
      hf, hs, gaugeProduct, true_and, List.mem_cons]
    intro p hp
    rcases hp with rfl | hp
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    obtain ⟨i, hi, he⟩ := h p hp
    exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

def roundLeft (L : Matrix (EndIndex s d) κ ℂ) (j : Entry s d) : Matrix Unit κ ℂ :=
  Matrix.of fun _ i => L (j.1 2, j.2 1) i

def roundRight (R : Matrix κ (EndIndex s d) ℂ) (j : Entry s d) : Matrix κ Unit ℂ :=
  Matrix.of fun i _ => R i (j.1 1, j.2 0)

theorem roundChain_contract (M : (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (L : Matrix (EndIndex s d) κ ℂ) (R : Matrix κ (EndIndex s d) ℂ)
    (j : Entry s d) :
    roundChain M L R j =
      (roundLeft L j * (gaugeProduct (M (j.1 0)) s * roundRight R j)) () () := by
  unfold roundChain
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, roundLeft, roundRight, Matrix.of_apply]

theorem roundChain_eval (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (L : Matrix (EndIndex s d) κ GaussianInt[X]) (R : Matrix κ (EndIndex s d) GaussianInt[X])
    (a l m r : ℕ) (y : ChainEntries s d t) :
    gaussianEval gaussianPlus (a+t*(l+s*m+r)) 2 (weightedChain q M L R y) =
      gaussianEval gaussianPlus a 2 q * ∏ k : Fin t,
        roundChain (fun w i => (M w i).map (gaussianEval gaussianPlus m 2))
          (L.map (gaussianEval gaussianPlus l 2)) (R.map (gaussianEval gaussianPlus r 2)) (y k) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  unfold roundChain weightedChain
  simp_rw [← gaussianMatrix_chain gaussianPlus m 2 h2,
    ← gaussianMatrix_mul gaussianPlus l _ 2 h2, ← gaussianMatrix_mul gaussianPlus _ r 2 h2]
  simp only [Matrix.map_apply, gaussianEval, map_mul, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_add, neg_add, zpow_add₀ h2, Nat.cast_mul, mul_comm (t : ℤ),
    ← neg_mul, _root_.zpow_mul, zpow_natCast]
  ring

theorem roundChain_sum (q : Ω → GaussianInt[X])
    (M : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (L : Ω → Matrix (EndIndex s d) κ GaussianInt[X]) (R : Ω → Matrix κ (EndIndex s d) GaussianInt[X])
    (a l m r : ℕ) (y : ChainEntries s d t) :
    let N := a+t*(l+s*m+r)
    let p := ∑ i, weightedChain (q i) (M i) (L i) (R i) y
    let Z := fun i => roundChain (fun w j => (M i w j).map (gaussianEval gaussianPlus m 2))
          ((L i).map (gaussianEval gaussianPlus l 2)) ((R i).map (gaussianEval gaussianPlus r 2))
    ((∑ i, gaussianEval gaussianPlus a 2 (q i) • powerVector (Z i) t) y).re =
      ∑ k ∈ gaussianSupport N p, (gaussianRealCoeff N p k : ℝ) * (2 : ℝ) ^ k := by
  intro N p Z
  rw [← gaussian_projection_two]
  apply congrArg Complex.re
  have he : gaussianEval gaussianPlus N 2 p =
      ∑ i, gaussianEval gaussianPlus N 2 (weightedChain (q i) (M i) (L i) (R i) y) := by
    simp only [p, gaussianEval, map_sum, Finset.mul_sum]
  rw [he]
  simp [N, roundChain_eval, Z, powerVector, arrayPower]

end
end Q484.MovingCompare
