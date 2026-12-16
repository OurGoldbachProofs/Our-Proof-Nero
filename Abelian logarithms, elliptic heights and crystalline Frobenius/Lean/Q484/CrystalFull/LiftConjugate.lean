import Q484.CrystalFull.ResiduePoint
import Q484.CrystalFull.LiftSpecified

namespace Q484.CrystalFull

/-- Conjugate a model with both of its marked fibres. In particular, no
coefficient formula for the special fibre has to be chosen in advance. -/
theorem conjugate_fibre {R k : Type*} [CommRing R] [Field k] [DecidableEq k]
    (s : R →+* k) (g : R →+* R) (ρ : k ≃+* k)
    (compat : s.comp g = ρ.toRingHom.comp s)
    (W : WeierstrassCurve R) (T : Bool × Bool → MvPolynomial Bool R)
    (C : WeierstrassCurve k) [C.toAffine.IsElliptic]
    [(C.map ρ.toRingHom).toAffine.IsElliptic]
    (a : AddMonoid.End C.toAffine.Point)
    (curve : W.map s = C) (graph : represents C (MvPolynomial.map s ∘ T) a) :
    (W.map g).map s = C.map ρ.toRingHom ∧
    ∃ b : AddMonoid.End (C.map ρ.toRingHom).toAffine.Point,
      represents (C.map ρ.toRingHom) (MvPolynomial.map s ∘ (MvPolynomial.map g ∘ T)) b ∧
      ∀ x, b (point_conjugacy ρ C x) = point_conjugacy ρ C (a x) := by
  refine ⟨by rw [WeierstrassCurve.map_map,compat,← WeierstrassCurve.map_map,curve],?_⟩
  obtain ⟨b,hb,comm⟩ := represents_conjugate_strong ρ C _ a graph
  refine ⟨b,?_,comm⟩
  have eq : MvPolynomial.map s ∘ (MvPolynomial.map g ∘ T) =
      fun j => MvPolynomial.map ρ.toRingHom ((MvPolynomial.map s ∘ T) j) := by
    funext j
    simp only [Function.comp_apply,MvPolynomial.map_map,compat]
  rw [eq]
  exact hb

end Q484.CrystalFull
