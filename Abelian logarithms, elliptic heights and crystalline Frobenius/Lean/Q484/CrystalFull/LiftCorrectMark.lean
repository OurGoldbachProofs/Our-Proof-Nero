import Q484.CrystalFull.LiftLinearMarking
import Q484.CrystalFull.ResidueSemilinear

namespace Q484.CrystalFull
open Q484.Crystal

/-- The marked isomorphism survives both changes of embedding. Its
coordinate formula has coefficients in the residue field, with no
Frobenius applied to the input point. -/
theorem corrected_linear_marking {F k : Type*} [Field F] [Field k] [DecidableEq k]
    (V : WeierstrassCurve F) (T : Bool × Bool → MvPolynomial Bool F)
    (u v : F →+* k) (ρ : k ≃+* k) (hρ : ρ.toRingHom.comp u = v)
    (C D : WeierstrassCurve k) [C.toAffine.IsElliptic] [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (hC : V.map u = C) (hD : V.map v = D)
    (a : AddMonoid.End C.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (ha : represents C (MvPolynomial.map u ∘ T) a)
    (hb : represents D (MvPolynomial.map v ∘ T) b)
    (W : WeierstrassCurve k) [W.toAffine.IsElliptic]
    [(W.map ρ.toRingHom).toAffine.IsElliptic]
    (e : W.toAffine.Point ≃+ C.toAffine.Point) (he : traceLinearCoords e)
    (c : AddMonoid.End W.toAffine.Point)
    (d : AddMonoid.End (W.map ρ.toRingHom).toAffine.Point)
    (hc : ∀ x, e (c x) = a (e x))
    (hd : ∀ x, d (point_conjugacy ρ W x) = point_conjugacy ρ W (c x)) :
    ∃ f : (W.map ρ.toRingHom).toAffine.Point ≃+ D.toAffine.Point,
      traceLinearCoords f ∧ ∀ x, f (d x) = b (f x) := by
  obtain ⟨g,hg,comm⟩ := residue_marked_semilinear V T u v ρ hρ C D hC hD a b ha hb
  let j := point_conjugacy ρ W
  refine ⟨j.symm.trans (e.trans g),linear_marking_of_twists ρ j g
    (point_conjugacy_coords ρ W) hg e he,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := j.surjective y
  have h : d (j x) = j (c x) := hd x
  simp only [h,AddEquiv.trans_apply,j.symm_apply_apply,hc,comm]

end Q484.CrystalFull
