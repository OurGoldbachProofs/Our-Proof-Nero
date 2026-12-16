import Q484.HeightFull.MarkProject
import Q484.HeightFull.ChartReceiving
import Q484.Height.Cocycle

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal MvPolynomial
noncomputable section

variable {I J F K V : Type}

/-- Coordinates in the algebraic frame. A missing index is a pure direction,
with zero marking. The class of the torus extension is unchanged by n₀. -/
def chartArgument [CommRing K] (row col : J → I) (n₀ : ℕ) (x : MarkParam I J → K) :
    Option (MarkIndex I J) → K
  | none => 0
  | some (.inl z) => (n₀ : K) * x (.inl (.inl z))
  | some (.inr j) => (n₀ : K) * (x (.inl (.inr j)) +
      x (.inr (col j)) * x (.inl (.inl (row j,0))) -
      x (.inl (.inl (col j,0))) * x (.inl (.inl (row j,1))))

theorem chartArgument_map [CommRing F] [CommRing K] (φ : F →+* K) (row col : J → I)
    (n₀ : ℕ) (x : MarkParam I J → F) (j : Option (MarkIndex I J)) :
    φ (chartArgument row col n₀ x j) = chartArgument row col n₀ (φ ∘ x) j := by
  rcases j with _ | (i|e) <;> simp [chartArgument]

variable [Field F] [Field K]
def chartSubstitution (row col : J → I) (n₀ : ℕ) (u : V → Option (MarkIndex I J))
    (D : MvPolynomial V F) : MvPolynomial (MarkParam I J) F :=
  aeval (chartArgument row col n₀ (X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u) D

theorem chartSubstitution_eval (φ : F →+* K) (row col : J → I)
    (n₀ : ℕ) (u : V → Option (MarkIndex I J)) (D : MvPolynomial V F) (z : MarkParam I J → K) :
    eval z (MvPolynomial.map φ (chartSubstitution row col n₀ u D)) =
      eval (chartArgument row col n₀ z ∘ u) (MvPolynomial.map φ D) := by
  unfold chartSubstitution
  induction D using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change eval z (MvPolynomial.map φ (C a)) = _
    simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha, aeval_X, map_mul, map_X, map_mul, eval_X]
    congr 1
    simp only [Function.comp_apply]
    rcases u i with _ | (j|e) <;> simp [chartArgument]

theorem chartSubstitution_degree (row col : J → I)
    (n₀ : ℕ) (u : V → Option (MarkIndex I J)) (D : MvPolynomial V F) :
    (chartSubstitution row col n₀ u D).totalDegree ≤ D.totalDegree * 2 := by
  classical
  let Z := chartArgument row col n₀ (X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u
  have hZ (i : V) : (Z i).totalDegree ≤ 2 := by
    dsimp only [Z,Function.comp_apply]
    rcases u i with _ | (j|e)
    · simp [chartArgument]
    · unfold chartArgument
      refine (totalDegree_mul _ _).trans ?_
      rw [← map_natCast (C : F →+* MvPolynomial (MarkParam I J) F) n₀, totalDegree_C]
      simp
    · unfold chartArgument
      refine (totalDegree_mul _ _).trans ?_
      rw [← map_natCast (C : F →+* MvPolynomial (MarkParam I J) F) n₀, totalDegree_C,zero_add]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ?_ ((totalDegree_mul _ _).trans ?_))) ((totalDegree_mul _ _).trans ?_)) <;> simp
  change (aeval Z D).totalDegree ≤ _
  conv_lhs => rw [D.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (D.coeff d) : MvPolynomial (MarkParam I J) F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h := Nat.mul_le_mul_right 2 (show (∑ i ∈ d.support, d i) ≤ D.totalDegree from le_totalDegree hd)
  rw [Finset.sum_mul] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  exact (totalDegree_pow _ _).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d i) (hZ i))

end
end Q484.HeightGrid
