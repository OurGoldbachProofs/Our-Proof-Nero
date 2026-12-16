import Q484.HeightGrid.Contract

namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
noncomputable section
variable {I J K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

def fixedDegree : ℕ :=
  Finset.univ.sup fun w : Word I J r =>
    (markedJet row col (2*r) (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ))
      (rename Sum.inl f) w).totalDegree

theorem coefficients_degree (σ : F →+* K) (w : Word I J r) :
    (MvPolynomial.map σ (coefficients row col r f a F w)).totalDegree ≤
      fixedDegree row col r f a := by
  unfold coefficients fixedDegree
  simp only [map_map, totalDegree, support_map_of_injective _ (σ.comp (algebraMap ℚ F)).injective]
  exact Finset.le_sup (f := fun w => (markedJet row col (2*r)
    (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ))
    (rename Sum.inl f) w).totalDegree) (Finset.mem_univ w)

theorem contract_degree (σ : F →+* K) (A : Word I J r → MvPolynomial (MarkParam I J) F)
    (d : ℕ) (h : ∀ w, (MvPolynomial.map σ (A w)).totalDegree ≤ d) :
    (MvPolynomial.map σ (contract row col r f a A)).totalDegree ≤ d + fixedDegree row col r f a := by
  rw [contract, map_sum]
  generalize (Finset.univ : Finset (Word I J r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw, map_mul]
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add (h w) (coefficients_degree row col r f a σ w))) ih)

end
end Q484.HeightGrid

