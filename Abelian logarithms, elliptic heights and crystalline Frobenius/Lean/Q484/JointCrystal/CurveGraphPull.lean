import Q484.JointCrystal.CurveGraphUnit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.AddSection
attribute [local instance] sectionAlgebra

variable {K I : Type} [Field K] {A : AbelianVariety K}
    {B : Fin 3 → Type} [∀ r, CommRing (B r)] [∀ r, Algebra K (B r)]
    (f : ∀ r, factor (K := K) B r ⟶ A.variety)
    (D : Model A B f)
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (s : ∀ r, factor (K := K) B r ⟶ G)
    (proj : schemePoints G D.T →+ schemePoints A.variety D.T)
    (inc : Additive (Γ(D.T.left, ⊤)ˣ) →+ schemePoints G D.T)
    (hex : proj.ker ≤ inc.range)
    (hs : ∀ i, proj (Additive.ofMul (D.p i ≫ s i)) = Additive.ofMul (D.p i ≫ f i))

include hex hs in
theorem graphKernelPull
    (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r))) :
    ∃ P Q : MvPolynomial (Fin 3 × I) K,
    ∀ (L : Type) [Field L] [Algebra K L] (φ : ∀ r, B r →ₐ[K] L),
      (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2 →
      ∀ (tor : Additive Lˣ →+ schemePoints G (Over.mk (fieldSpecMap K L))),
      (∀ (u : Over.mk (fieldSpecMap K L) ⟶ D.T) (g : Γ(D.T.left, ⊤)ˣ),
        restrictPoints G u (inc (Additive.ofMul g)) =
          tor (Additive.ofMul (Units.map (ev u).toMonoidHom g))) →
      ∃ z : Lˣ,
        MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) P = z.val ∧
        MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) Q = z.inv ∧
        Additive.ofMul (chartPull (φ 0) ≫ s 0) + Additive.ofMul (chartPull (φ 1) ≫ s 1) =
          tor (Additive.ofMul z) + Additive.ofMul (chartPull (φ 2) ≫ s 2) := by
  obtain ⟨g,hg⟩ := graphKernelUnit f D s proj inc hex hs
  obtain ⟨P,Q,_,_,h⟩ := graphChartUnitPolynomials f x hx D g
  refine ⟨P,Q,?_⟩
  intro L _ _ φ he tor htor
  obtain ⟨u,hu,hP,hQ,_⟩ := h L φ he
  refine ⟨Units.map (ev u).toMonoidHom g,hP,hQ,?_⟩
  have hv := htor u g
  rw [hg,map_sub,map_add] at hv
  change Additive.ofMul (u ≫ D.p 0 ≫ s 0) + Additive.ofMul (u ≫ D.p 1 ≫ s 1) -
    Additive.ofMul (u ≫ D.p 2 ≫ s 2) = _ at hv
  simp only [← Category.assoc,hu] at hv
  exact sub_eq_iff_eq_add.mp hv

end Q484.JointCrystal
