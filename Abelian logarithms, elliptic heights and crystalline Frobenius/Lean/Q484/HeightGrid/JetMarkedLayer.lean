import Q484.HeightGrid.JetLayer
import Q484.Crystal.Frame

namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
noncomputable section
variable {I J T F K : Type} [Field F] [NormedField K]

/-- The second summand indexes the fixed reciprocal x-coordinates.
Both uses of a marked logarithm have the same polynomial variable. -/
def smallCoordinate (c : I → F) : MarkIndex I J ⊕ I → MvPolynomial (MarkIndex I J ⊕ I) F
  | .inl j => X (.inl j)
  | .inr i => C (c i)

theorem markedCoordinate_degree (h d : ℕ) (s : Finset T)
    (jet : T → MvPolynomial (MarkIndex I J ⊕ I) F)
    (c : I → F) (index : T → Fin h → MarkIndex I J ⊕ I)
    (hj : ∀ t ∈ s, (jet t).totalDegree ≤ d) :
    (markedLayer h s jet (fun t j => smallCoordinate c (index t j))).totalDegree ≤ h + d := by
  unfold markedLayer
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  rw [Nat.add_comm h d]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hj t ht) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  have he (j : Fin h) : (smallCoordinate c (index t j)).totalDegree ≤ 1 := by
    cases index t j <;> simp [smallCoordinate]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j))

theorem markedCoordinate_gauss (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (h : ℕ) (s : Finset T) (jet : T → MvPolynomial (MarkIndex I J ⊕ I) F)
    (c : I → F) (index : T → Fin h → MarkIndex I J ⊕ I)
    (σ : F →+* K) (x : MarkIndex I J ⊕ I → K) (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (R : MarkIndex I J ⊕ I → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * r)
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * r)
    (hj : ∀ t ∈ s, ‖eval x (MvPolynomial.map σ (jet t))‖ *
      ∏ j, R (index t j) ≤ B) :
    ‖eval x (MvPolynomial.map σ (markedLayer h s jet
      (fun t j => smallCoordinate c (index t j))))‖ ≤ B * r ^ h := by
  refine markedLayer_gauss ultra h s jet (fun t j => smallCoordinate c (index t j))
    ((eval x).comp (MvPolynomial.map σ)) B r hB hr (fun t j => R (index t j))
    (fun t j => pos _) hj ?_
  intro t _ j
  cases index t j with
  | inl k => simpa [smallCoordinate] using hx k
  | inr i => simpa [smallCoordinate] using hc i

end
end Q484.HeightGrid


