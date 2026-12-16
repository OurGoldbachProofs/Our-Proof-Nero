import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Evaluation of a regular section commutes with extension of the point's field. -/
theorem sectionValue_fieldSpecMap {X : Scheme.{u}} (U : X.Opens) (s : Γ(X, U))
    (x : Spec (.of K) ⟶ X)
    (hx : (fieldSpecMap K L ≫ x) (⊥ : PrimeSpectrum L) ∈ U)
    (hx' : x (⊥ : PrimeSpectrum K) ∈ U) :
    sectionValue U s (fieldSpecMap K L ≫ x) hx = algebraMap K L (sectionValue U s x hx') := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := by
    intro y _
    change x y ∈ U
    rw [show y = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
    exact hx'
  have he := Scheme.Hom.appLE_comp_appLE (fieldSpecMap K L) x U ⊤ ⊤ h le_rfl
  have happ : (fieldSpecMap K L).appLE ⊤ ⊤ le_rfl = (fieldSpecMap K L).appTop :=
    Scheme.Hom.appLE_eq_app (fieldSpecMap K L) (U := ⊤)
  rw [happ] at he
  have hv := congrArg (fun g : Γ(X, U) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g s)) he.symm
  exact hv.trans (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L))) (x.appLE U ⊤ h s))

theorem RegularChart.eval_fieldPointArrow {A : Over (Spec (.of K))}
    {e : fieldSource K ⟶ A} {ρ : Type*} [Fintype ρ] (C : RegularChart A e ρ)
    (x : fieldSource K ⟶ A)
    (hx : (fieldPointArrow K L ≫ x).left (⊥ : PrimeSpectrum L) ∈ C.U)
    (hx' : pointSupport A x ∈ C.U) (i : ρ) :
    C.eval (fieldPointArrow K L ≫ x) hx i = algebraMap K L (C.evalK x hx' i) :=
  sectionValue_fieldSpecMap (K := K) (L := L) C.U (C.coord i) x.left hx hx'

end Q484.Geometry
