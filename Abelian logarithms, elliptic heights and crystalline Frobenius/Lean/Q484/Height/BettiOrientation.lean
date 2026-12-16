import Q484.Height.WeilTransfer
import Q484.Height.OrientedWeil

namespace Q484.Height

/-- The negative of the off-diagonal entry of a unimodular alternating
integral form in a lattice basis has a single integral sign. -/
theorem betti_sign (E : Matrix (Fin 2) (Fin 2) ℤ)
    (diag : ∀ i, E i i = 0) (skew : ∀ i j, E i j = -E j i)
    (unit : IsUnit E.det) : -E 0 1 = 1 ∨ -E 0 1 = -1 := by
  rw [Matrix.det_fin_two, diag, diag, skew 1 0, zero_mul, zero_sub, mul_neg,
    neg_neg] at unit
  have h : IsUnit (E 0 1) := isUnit_of_mul_isUnit_left unit
  rcases Int.isUnit_iff.mp h with hp | hn
  · right
    rw [hp]
  · left
    rw [hn, neg_neg]

/-- Milne (1986), §16, Example 16.3, pp.132–133: the comparison with
the negative Riemann form on the two chosen vectors is the input
comparison. All remaining values follow from alternation. -/
theorem betti_orientation (E : Matrix (Fin 2) (Fin 2) ℤ)
    (diag : ∀ i, E i i = 0) (skew : ∀ i j, E i j = -E j i)
    (unit : IsUnit E.det) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = -E 0 1 ∧
      ∀ {L A : Type} [Field L] [AddCommGroup A] (N : ℕ) [Fact N.Prime]
        (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
        (basis : killedBy N A ≃+ (ZMod N × ZMod N))
        (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ))),
        (∀ x, e x x = 0) →
        root (e (basis.symm (1,0)) (basis.symm (0,1))) = ((-E 0 1 : ℤ) : ZMod N) →
        ∀ v w, weilTransfer N root basis e v w = (ε : ZMod N) * markDet v w := by
  refine ⟨-E 0 1, betti_sign E diag skew unit, rfl, ?_⟩
  intro L A _ _ N _ root basis e alt comparison v w
  rw [oriented_weil _ (weilTransfer_alt N root basis e alt), weilTransfer_apply, comparison]

end Q484.Height
