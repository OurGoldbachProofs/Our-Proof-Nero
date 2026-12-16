import Q484.AddGraph.PullGlobal

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.AddChange
noncomputable section

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
  {T : Over (Spec (.of K))} (u : Over.mk (chartBase K R) ⟶ T)
  (V : T.left.Opens) (hu : ⊤ ≤ u.left ⁻¹ᵁ V) (s : Γ(T.left, V))

/-- With R = MvPolynomial (Fin E.degree) B and T = E.total this gives the
polynomial of a regular coordinate in the vector variables over the base B. -/
def regularPull : R :=
  (Scheme.ΓSpecIso (.of R)).hom (u.left.appLE V ⊤ hu s)

include hu in
theorem regularPull_mem (φ : R →ₐ[K] L) :
    (chartPull φ ≫ u).left (⊥ : PrimeSpectrum L) ∈ V :=
  hu (show (chartPull φ).left (⊥ : PrimeSpectrum L) ∈ (⊤ : (Spec (.of R)).Opens)
    from trivial)

theorem regularPull_eval (φ : R →ₐ[K] L) :
    φ (regularPull u V hu s) =
      ambientEval (L := L) V (chartPull φ ≫ u) (regularPull_mem u V hu φ) s := by
  let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have he := Scheme.Hom.appLE_comp_appLE f u.left V ⊤ ⊤ hu le_rfl
  have happ : f.appLE ⊤ ⊤ le_rfl = f.appTop := Scheme.Hom.appLE_eq_app f (U := ⊤)
  rw [happ] at he
  have h := congrArg (fun g : Γ(T.left, V) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g s)) he
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))
    (u.left.appLE V ⊤ hu s)).symm.trans h

end
end Q484.AddChange
