import Q484.AddSection.Charts

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.AddSection
attribute [local instance] sectionAlgebra

variable {K I : Type} [Field K] {A : AbelianVariety K}
    {B : Fin 3 → Type} [∀ r, CommRing (B r)] [∀ r, Algebra K (B r)]
    (f : ∀ r, factor (K := K) B r ⟶ A.variety)
    (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r)))
    (D : Model A B f)

include hx in
theorem graphChartUnitPolynomials (g : Γ(D.T.left, ⊤)ˣ) :
    ∃ P Q : MvPolynomial (Fin 3 × I) K,
      MvPolynomial.aeval (D.coord x) P = g.val ∧
      MvPolynomial.aeval (D.coord x) Q = g.inv ∧
      ∀ (L : Type) [Field L] [Algebra K L] (φ : ∀ r, B r →ₐ[K] L),
      (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2 →
      ∃ u : Over.mk (fieldSpecMap K L) ⟶ D.T, (∀ r, u ≫ D.p r = chartPull (φ r)) ∧
        MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) P = ev u g.val ∧
        MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) Q = ev u g.inv ∧
        MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) P *
          MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) Q = 1 := by
  obtain ⟨P,hP⟩ := D.generated x hx g.val
  obtain ⟨Q,hQ⟩ := D.generated x hx g.inv
  refine ⟨P,Q,hP,hQ,?_⟩
  intro L _ _ φ he
  obtain ⟨u,hu⟩ := D.liftPoints φ he
  refine ⟨u,hu,?_⟩
  have hc : (fun j => ev u (D.coord x j)) = fun j : Fin 3 × I => φ j.1 (x j.1 j.2) :=
    funext (model_coord_eval f x D φ u hu)
  rw [← hc,← ev_aeval,← ev_aeval,hP,hQ,← map_mul,g.val_inv,map_one]
  exact ⟨rfl,rfl,rfl⟩

theorem graphKernelUnit {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (s : ∀ r, factor (K := K) B r ⟶ G)
    (proj : schemePoints G D.T →+ schemePoints A.variety D.T)
    (inc : Additive (Γ(D.T.left, ⊤)ˣ) →+ schemePoints G D.T)
    (hex : proj.ker ≤ inc.range)
    (hs : ∀ i, proj (Additive.ofMul (D.p i ≫ s i)) = Additive.ofMul (D.p i ≫ f i)) :
    ∃ g : Γ(D.T.left, ⊤)ˣ, inc (Additive.ofMul g) =
      Additive.ofMul (D.p 0 ≫ s 0) + Additive.ofMul (D.p 1 ≫ s 1) -
        Additive.ofMul (D.p 2 ≫ s 2) := by
  have h : Additive.ofMul (D.p 0 ≫ s 0) + Additive.ofMul (D.p 1 ≫ s 1) -
      Additive.ofMul (D.p 2 ≫ s 2) ∈ proj.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_add,hs,hs,hs,D.addition,sub_self]
  obtain ⟨g,hg⟩ := hex h
  exact ⟨g.toMul,hg⟩

end Q484.JointCrystal
