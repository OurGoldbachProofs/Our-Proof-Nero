import Q484.Local.LieDerivative
import Q484.Local.TranslateGerm
import Q484.Local.ChartCharacters

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local

attribute [local instance] chartAlgebra

theorem translatedDerivative {K : Type*} [NormedField K] [IsAlgClosed K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)
    (he : e = (0 : schemePoints A (fieldSource K)).toMul)
    [IsReduced Γ(A.left, C.U)] [Algebra.FiniteType K Γ(A.left, C.U)]
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (v : lieSpace A e)
    (reg : ∀ i, ∃ g : Γ(A.left, C.U), ∀ (x : fieldSource K ⟶ A)
      (hx : pointSupport A x ∈ C.U),
      chartEvaluation C x hx g = Lie.eval A e v (translateGerm C he x hx (C.coord i))) :
    ∃ D : Γ(A.left, C.U) →+ Γ(A.left, C.U),
      (∀ a : K, D (chartConstants C a) = 0) ∧
      (∀ a b, D (a*b) = D a * b + a * D b) ∧
      ∀ f (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U),
        chartEvaluation C x hx (D f) = Lie.eval A e v (translateGerm C he x hx f) := by
  obtain ⟨D, hc, hl, hv⟩ := chartLieDerivative C.coord gen _
    (chartEvaluation_surjective C hU) (fun x => translateGerm C he x.val x.property)
    (fun x => translateGerm_constants C he x.val x.property)
    (fun x => translateGerm_augmentation C he x.val x.property) v
    (fun i => by
      obtain ⟨g, hg⟩ := reg i
      exact ⟨g, fun x => hg x.val x.property⟩)
  exact ⟨D, hc, hl, fun f x hx => hv f ⟨x, hx⟩⟩

end Q484.Local
