import Q484.Height.RootBasis
import Q484.Height.BettiOrientation

namespace Q484.Height

variable (N : ℕ) [Fact N.Prime] {L : Type} [Field L] (ζ : Lˣ)
    (hζ : IsPrimitiveRoot ζ N)

private noncomputable def rawBettiRoot (h : IsPrimitiveRoot ζ N) :
    killedBy N (Additive Lˣ) ≃+ ZMod N := by
  refine (killedUnitsRoots N L).trans ?_
  rw [← h.zpowers_eq]
  exact h.zmodEquivZPowers.symm

private def bettiGenerator (h : IsPrimitiveRoot ζ N) : killedBy N (Additive Lˣ) :=
  ⟨Additive.ofMul ζ, h.pow_eq_one⟩

private theorem bettiGenerator_ne (h : IsPrimitiveRoot ζ N) :
    rawBettiRoot N ζ h (bettiGenerator N ζ h) ≠ 0 := by
  intro he
  have hz := (rawBettiRoot N ζ h).injective (he.trans (map_zero _).symm)
  have hu : ζ = 1 := congrArg (fun x : killedBy N (Additive Lˣ) => x.val.toMul) hz
  exact h.ne_one (Fact.out : Nat.Prime N).one_lt hu

/-- Normalize the cyclic coordinate at the specified primitive root. -/
noncomputable def bettiRoot (h : IsPrimitiveRoot ζ N) :
    killedBy N (Additive Lˣ) ≃+ ZMod N :=
  let b := rawBettiRoot N ζ h
  let u := b (bettiGenerator N ζ h)
  have hn : u ≠ 0 := bettiGenerator_ne N ζ h
  { toFun := fun x => b x / u
    invFun := fun x => b.symm (x * u)
    left_inv := by intro x; change b.symm (b x / u * u) = x; rw [div_mul_cancel₀ _ hn, b.symm_apply_apply]
    right_inv := by intro x; change b (b.symm (x * u)) / u = x; rw [b.apply_symm_apply, mul_div_cancel_right₀ _ hn]
    map_add' := by intro x y; rw [map_add, add_div] }

include hζ in
theorem bettiRoot_zpow (x : killedBy N (Additive Lˣ)) (m : ℤ)
    (hx : x.val.toMul = ζ ^ m) : bettiRoot N ζ hζ x = (m : ZMod N) := by
  have hv : x = m • bettiGenerator N ζ hζ := by
    apply Subtype.ext
    exact congrArg Additive.ofMul hx
  rw [hv, map_zsmul, zsmul_eq_mul]
  change (m : ZMod N) * (rawBettiRoot N ζ hζ (bettiGenerator N ζ hζ) /
    rawBettiRoot N ζ hζ (bettiGenerator N ζ hζ)) = _
  rw [div_self (bettiGenerator_ne N ζ hζ), mul_one]

theorem betti_roots_orientation (E : Matrix (Fin 2) (Fin 2) ℤ)
    (diag : ∀ i, E i i = 0) (skew : ∀ i j, E i j = -E j i)
    (unit : IsUnit E.det) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = -E 0 1 ∧
      ∀ {M A : Type} [Field M] [AddCommGroup A] (n : ℕ) [Fact n.Prime]
        (z : Mˣ) (hz : IsPrimitiveRoot z n)
        (basis : killedBy n A ≃+ (ZMod n × ZMod n))
        (e : killedBy n A →+ (killedBy n A →+ killedBy n (Additive Mˣ))),
        (∀ x, e x x = 0) →
        (e (basis.symm (1,0)) (basis.symm (0,1))).val.toMul = z ^ (-E 0 1) →
        ∀ v w, weilTransfer n (bettiRoot n z hz) basis e v w =
          (ε : ZMod n) * markDet v w := by
  obtain ⟨ε, hs, he, hw⟩ := betti_orientation E diag skew unit
  refine ⟨ε, hs, he, ?_⟩
  intro M A _ _ n _ z hz basis e alt comparison
  exact hw n (bettiRoot n z hz) basis e alt
    (bettiRoot_zpow n z hz _ (-E 0 1) comparison)

end Q484.Height

