import Q484.Height.BettiRoots
import Q484.Height.BettiBasis

namespace Q484.Height

/-- The Milne comparison on the two lattice generators determines the
normalized coordinate and implies nondegeneracy of the whole pairing. -/
theorem betti_compare {L A : Type} [Field L] [AddCommGroup A]
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (N : ℕ) [Fact N.Prime] (π : ℤ × ℤ →+ killedBy N A)
    (surj : Function.Surjective π)
    (ker : ∀ z : ℤ × ℤ, π z = 0 ↔ ∃ w : ℤ × ℤ, z = N • w)
    (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ N)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (alt : ∀ x, e x x = 0)
    (comparison : (e (π (1,0)) (π (0,1))).val.toMul = ζ ^ (-E 0 1)) :
    (∀ x, (∀ y, e x y = 0) → x = 0) ∧
    bettiRoot N ζ hζ (e ((bettiBasis N π surj ker).symm (1,0))
      ((bettiBasis N π surj ker).symm (0,1))) = ((-E 0 1 : ℤ) : ZMod N) := by
  let b := bettiBasis N π surj ker
  let r := bettiRoot N ζ hζ
  have hc : r (e (b.symm (1,0)) (b.symm (0,1))) = ((-E 0 1 : ℤ) : ZMod N) := by
    unfold b r
    rw [bettiBasis_symm_fst, bettiBasis_symm_snd]
    exact bettiRoot_zpow N ζ hζ _ _ comparison
  refine ⟨?_, hc⟩
  have diag (i : Fin 2) : E i i = 0 := by
    have hi := skew i i
    omega
  have hn : ((-E 0 1 : ℤ) : ZMod N) ≠ 0 := by
    rcases betti_sign E diag skew unit with h | h <;> rw [h] <;> simp
  intro x hx
  have hd (w : ZMod N × ZMod N) : markDet (b x) w = 0 := by
    have hz : weilTransfer N r b e (b x) w = 0 := by
      rw [weilTransfer_apply, AddEquiv.symm_apply_apply, hx, map_zero]
    rw [oriented_weil _ (weilTransfer_alt N r b e alt), weilTransfer_apply, hc] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
  apply b.injective
  rw [map_zero]
  apply Prod.ext
  · simpa [markDet] using hd (0,1)
  · simpa [markDet] using hd (1,0)

end Q484.Height
