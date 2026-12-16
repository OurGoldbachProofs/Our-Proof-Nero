import Q484.CrystalFull.ResiduePoint
import Q484.Crystal.TraceChangeResidue

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine

/-- Transport the geometric reduction map to a different valuation.
This also treats points mapping to infinity. -/
theorem change_place_point_reduction
    {R R' K k l : Type*} [CommRing R] [CommRing R'] [Field K] [Field k] [Field l]
    [DecidableEq K] [DecidableEq k] [DecidableEq l]
    (i : R →+* K) (j : R' →+* K) (s : R →+* k) (t : R' →+* l)
    (g : R ≃+* R') (σ : K ≃+* K) (ρ : k ≃+* l)
    (gK : ∀ a, j (g a) = σ (i a)) (gk : ∀ a, t (g a) = ρ (s a))
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (red : E.toAffine.Point → D.toAffine.Point)
    (spec : TracePointResidue i s E D red) :
    TracePointResidue j t (E.map σ.toRingHom) (D.map ρ.toRingHom)
      (point_conjugacy ρ D ∘ red ∘ (point_conjugacy σ E).symm) := by
  have atImage (x : E.toAffine.Point) :
      (point_conjugacy ρ D ∘ red ∘ (point_conjugacy σ E).symm)
        (point_conjugacy σ E x) = point_conjugacy ρ D (red x) := by
    simp only [Function.comp_apply,AddEquiv.symm_apply_apply]
  constructor
  · exact (atImage .zero).trans (by rw [spec.origin]; rfl)
  · intro x y h bad
    obtain ⟨x,rfl⟩ := σ.surjective x
    obtain ⟨y,rfl⟩ := σ.surjective y
    have hx := (E.toAffine.map_nonsingular σ.toRingHom.injective x y).mp h
    have nb : ¬ ∃ a b : R, i a = x ∧ i b = y := by
      rintro ⟨a,b,rfl,rfl⟩
      exact bad ⟨g a,g b,gK a,gK b⟩
    exact (atImage (.some x y hx)).trans (by rw [spec.nonintegral x y hx nb]; rfl)
  · intro a b h
    obtain ⟨a,rfl⟩ := g.surjective a
    obtain ⟨b,rfl⟩ := g.surjective b
    simp only [gK,gk] at h ⊢
    have hx := (E.toAffine.map_nonsingular σ.toRingHom.injective _ _).mp h
    obtain ⟨hd,eq⟩ := spec.integral a b hx
    exact ⟨(D.toAffine.map_nonsingular ρ.toRingHom.injective _ _).mpr hd,
      (atImage (.some _ _ hx)).trans (by rw [eq]; rfl)⟩

end Q484.CrystalFull
