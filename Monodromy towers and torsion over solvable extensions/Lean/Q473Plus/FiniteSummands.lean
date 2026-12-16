import Q473Plus.SummandImage

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M]

theorem integralTypes_of_summands
    (coord : ∀ i : Member g d, LayerCoordinates p N i.variety.Points)
    {T : Type} [Finite T] (groups : T → Subgroup (Matrix.GeneralLinearGroup M ℤ_[p]))
    (code : Member g d → T)
    (s : ∀ i : Member g d, ImageSummand (LayerCoordinates.representation (Gal i.K) (coord i)).range
      (groups (code i))) : IntegralTypes g d p := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  let D := T × Matrix N M (ZMod p)
  let e := Fintype.equivFin D
  refine ⟨N, inferInstance, inferInstance, coord, Fintype.card D,
    fun i => e (code i, (s i).proj.map PadicInt.toZMod), ?_⟩
  intro i j h
  obtain ⟨he,hs⟩ := Prod.mk.inj (e.injective h)
  have transfer {a b : T} (eq : a = b)
      {H J : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])}
      (x : ImageSummand H (groups a)) (y : ImageSummand J (groups b))
      (same : x.proj.map PadicInt.toZMod = y.proj.map PadicInt.toZMod) :
      ∃ (u : Matrix.GeneralLinearGroup N ℤ_[p]) (f : H ≃* J),
        ∀ z, u * z.val = (f z).val * u := by
    subst b
    exact summand_conjugacy x y same
  exact transfer he (s i) (s j) hs

end Q473Plus
