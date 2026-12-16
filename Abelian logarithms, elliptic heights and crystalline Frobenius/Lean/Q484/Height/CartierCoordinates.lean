import Q484.Height.DualEvaluation
import Q484.Height.DualFibre
import Q484.Height.RootFixed

namespace Q484.Height
variable {L T A Γ : Type} [Field L] [AddCommGroup T] [AddCommGroup A]
  (N : ℕ) [Fact N.Prime]
  (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
  (basis : killedBy N A ≃+ (ZMod N × ZMod N))
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
  (pr : T →+ killedBy N A) (P q : A)
  (pair : T →+ (MarkedDivision N P → killedBy N (Additive Lˣ)))

noncomputable def cartierCoordinates :=
  dualEvaluation N root basis e pr (fibreValue N P pair) q

variable [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  [CharZero L] [IsAlgClosed L]

/-- The Cartier pairing is equivariant with values in μ_N. After
fixing elliptic torsion the Tate twist disappears, and the translated
dual marking supplies the precise shear on the original extension. -/
theorem cartierCoordinates_action
    (hq : N • q = P) (fixed : ∀ g : Γ, g • P = P)
    (pure : ∀ (g : Γ) (v : killedBy N A), torsionTranslate N g v = v)
    (perfect : ∀ v, (∀ w, e v w = 0) → v = 0)
    (weil : ∀ (g : Γ) v w, torsionTranslate N g (e v w) =
      e (torsionTranslate N g v) (torsionTranslate N g w))
    (add : ∀ y, ∀ a b : DivisionRep N P, pair y (Quotient.mk _ (addDivisionRep N P a b)) =
      pair y (Quotient.mk _ a) + pair y (Quotient.mk _ b))
    (restrict : ∀ y t, pair y (dualPureClass N P t) = e (pr y) t)
    (z z' : T) (g : Γ) (u : ZMod N × ZMod N)
    (diff : g • q - q = (basis.symm u).val)
    (equiv : ∀ d, pair z' (markedTranslate N P fixed g d) = torsionTranslate N g (pair z d)) :
    cartierCoordinates N root basis e pr P q pair z' (1,u) =
      cartierCoordinates N root basis e pr P q pair z (1,0) := by
  have hne : basis.symm (1,0) ≠ 0 := by
    intro h
    have ha := congrArg basis h
    rw [basis.apply_symm_apply,map_zero] at ha
    exact one_ne_zero (show (1 : ZMod N) = 0 from congrArg Prod.fst ha)
  obtain ⟨w,hw⟩ : ∃ w, e (basis.symm (1,0)) w ≠ 0 := by
    by_contra! h
    exact hne (perfect _ h)
  refine dualEvaluation_shift N root basis e pr (fibreValue N P pair) q z z' _ u diff ?_ ?_
  · intro t
    rw [fibreValue_shift N P pair add z' q hq t,restrict]
  · refine fibreValue_invariant N P pair fixed g z z' ?_ q hq
    intro d
    exact (equiv d).trans (root_fixed N e _ _ hw pure weil g _)

end Q484.Height
