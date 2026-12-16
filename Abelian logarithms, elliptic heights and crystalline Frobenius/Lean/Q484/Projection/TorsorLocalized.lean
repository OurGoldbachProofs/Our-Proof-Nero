import Q484.Projection.TorsorRing

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (d : Γ(X, U))

def localizedSections : Γ((X.basicOpen d).toScheme, ⊤) ≃+* Localization.Away d :=
  letI := hU.isLocalization_basicOpen d
  (X.basicOpen d).topIso.commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (.powers d) Γ(X, X.basicOpen d) (Localization.Away d)).toRingEquiv

theorem localizedSections_res (r : Γ(X, U)) :
    localizedSections hU d ((X.basicOpen d).topIso.inv
      (X.presheaf.map (homOfLE (X.basicOpen_le d)).op r)) =
        algebraMap Γ(X, U) (Localization.Away d) r := by
  letI := hU.isLocalization_basicOpen d
  let e := IsLocalization.algEquiv (.powers d) Γ(X, X.basicOpen d) (Localization.Away d)
  refine Eq.trans ?_ (e.commutes r)
  exact congrArg e (ConcreteCategory.congr_hom (X.basicOpen d).topIso.inv_hom_id
    (X.presheaf.map (homOfLE (X.basicOpen_le d)).op r))

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {V : A.variety.left.Opens} (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V))
  (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)

abbrev basicTorsorBase := Over.mk ((A.variety.left.basicOpen δ).ι ≫ A.variety.hom)

def basicTorsorArrow : basicTorsorBase δ ⟶ A.variety :=
  Over.homMk (A.variety.left.basicOpen δ).ι rfl

def restrictedSection : basicTorsorBase δ ⟶ E.total :=
  Over.homMk (A.variety.left.homOfLE (A.variety.left.basicOpen_le δ) ≫ s) (by
    rw [← Over.w E.projection, ← Category.assoc, Category.assoc _ s, hs,
      Scheme.homOfLE_ι]
    rfl)

include hs in
theorem restrictedSection_projection :
    restrictedSection E δ s hs ≫ E.projection = basicTorsorArrow δ := by
  apply Over.OverMorphism.ext
  change (A.variety.left.homOfLE (A.variety.left.basicOpen_le δ) ≫ s) ≫
    E.projection.left = _
  rw [Category.assoc, hs, Scheme.homOfLE_ι]
  rfl

def torsorLocalized :
    Γ(pullback (A.variety.left.basicOpen δ).ι E.projection.left, ⊤) ≃+*
      MvPolynomial (Fin E.degree) (Localization.Away δ) :=
  letI : IsAffine (basicTorsorBase δ).left := hV.basicOpen δ
  (torsorRingIso E (restrictedSection E δ s hs) (basicTorsorArrow δ)
    (restrictedSection_projection E δ s hs)).commRingCatIsoToRingEquiv.trans
      (MvPolynomial.mapEquiv _ (localizedSections hV δ))

theorem torsorLocalized_constants (r : Γ((A.variety.left.basicOpen δ).toScheme, ⊤)) :
    torsorLocalized E hV δ s hs
      ((pullback.fst (A.variety.left.basicOpen δ).ι E.projection.left).appTop r) =
        MvPolynomial.C (localizedSections hV δ r) := by
  letI : IsAffine (basicTorsorBase δ).left := hV.basicOpen δ
  have h := ConcreteCategory.congr_hom (torsorRingIso_constants E
    (restrictedSection E δ s hs) (basicTorsorArrow δ) (restrictedSection_projection E δ s hs)) r
  refine Eq.trans (congrArg (MvPolynomial.mapEquiv (Fin E.degree) (localizedSections hV δ)) h) ?_
  exact MvPolynomial.map_C _ _

theorem torsorLocalized_res (r : Γ(A.variety.left, V)) :
    torsorLocalized E hV δ s hs
      ((pullback.fst (A.variety.left.basicOpen δ).ι E.projection.left).appTop
        ((A.variety.left.basicOpen δ).topIso.inv
          (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op r))) =
        MvPolynomial.C (algebraMap Γ(A.variety.left, V) (Localization.Away δ) r) := by
  rw [torsorLocalized_constants, localizedSections_res]

theorem torsorLocalized_homOfLE (r : Γ(A.variety.left, V)) :
    torsorLocalized E hV δ s hs
      ((pullback.fst (A.variety.left.basicOpen δ).ι E.projection.left).appTop
        ((A.variety.left.homOfLE (A.variety.left.basicOpen_le δ)).appTop (V.topIso.inv r))) =
        MvPolynomial.C (algebraMap Γ(A.variety.left, V) (Localization.Away δ) r) := by
  have h : V.topIso.inv ≫ (A.variety.left.homOfLE (A.variety.left.basicOpen_le δ)).appTop =
      A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op ≫
        (A.variety.left.basicOpen δ).topIso.inv := by
    rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  refine Eq.trans ?_ (torsorLocalized_res E hV δ s hs r)
  exact congrArg (fun u => torsorLocalized E hV δ s hs
    ((pullback.fst (A.variety.left.basicOpen δ).ι E.projection.left).appTop u))
    (ConcreteCategory.congr_hom h r)

end
end Q484.Projection
