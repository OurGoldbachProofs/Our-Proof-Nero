import Q484.CrystalFull.ResiduePoint
import Q484.Crystal.TraceLinearEquiv

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine

/-- Applying the same automorphism to the source and the target of a
Weierstrass isomorphism leaves an honest linear coordinate change. -/
theorem linear_marking_across_places {k l : Type*} [Field k] [Field l] [DecidableEq k] [DecidableEq l]
    {C D : WeierstrassCurve.Affine k} {C' D' : WeierstrassCurve.Affine l}
    [C.IsElliptic] [D.IsElliptic] [C'.IsElliptic] [D'.IsElliptic]
    (ρ : k ≃+* l)
    (f : C.Point ≃+ C'.Point) (g : D.Point ≃+ D'.Point)
    (hf : ∀ x, affineCoords C' (f x) = ρ.toRingHom ∘ affineCoords C x)
    (hg : ∀ x, affineCoords D' (g x) = ρ.toRingHom ∘ affineCoords D x)
    (e : C.Point ≃+ D.Point) (he : traceLinearCoords e) :
    traceLinearCoords (f.symm.trans (e.trans g)) := by
  obtain ⟨a,b,c,d,t,h⟩ := he
  refine ⟨ρ a,ρ b,ρ c,ρ d,ρ t,fun y hy => ?_⟩
  obtain ⟨x,rfl⟩ := f.surjective y
  have hx : x ≠ 0 := fun hz => hy (hz ▸ map_zero f)
  obtain ⟨h1,h2⟩ := h x hx
  simp only [AddEquiv.trans_apply, f.symm_apply_apply,hg,hf,
    Function.comp_apply,h1,h2,map_add,map_mul]
  exact ⟨rfl,rfl⟩

end Q484.CrystalFull

