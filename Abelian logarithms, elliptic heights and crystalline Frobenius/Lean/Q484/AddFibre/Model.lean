import Q484.AddFibre.Graph
import Q484.AddGraph.Model

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.AddFibre
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K I : Type} [Field K] {A : AbelianVariety K}
    {B : Fin 3 → Type} [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    {f : ∀ r, factor (K := K) B r ⟶ A.variety} (D : Model A B f)
    (a : A.variety.left ⟶ space I K) (c : Fin 3 → I) (x : ∀ r, I → B r)
    (ht : ∀ r, ⊤ ≤ ((f r).left ≫ a) ⁻¹ᵁ U K (c r))
    (hr : ∀ r k, ratioAt ((f r).left ≫ a) (c r) (ht r) k =
      (Scheme.ΓSpecIso (.of (B r))).inv (x r k))

include ht in
theorem model_top (r : Fin 3) :
    ⊤ ≤ ((D.p r ≫ f r).left ≫ a) ⁻¹ᵁ U K (c r) := by
  intro t _
  exact ht r (show (D.p r).left t ∈ (⊤ : (factor (K := K) B r).left.Opens) from trivial)

include ht hr in
theorem model_coord (r : Fin 3) (k : I) :
    ratioAt ((D.p r ≫ f r).left ≫ a) (c r) (model_top D a c ht r) k =
      D.coord x (r,k) := by
  have hh : ⊤ ≤ ((D.p r).left ≫ (f r).left ≫ a) ⁻¹ᵁ U K (c r) := by
    intro t _
    exact ht r (show (D.p r).left t ∈ (⊤ : (factor (K := K) B r).left.Opens) from trivial)
  change ratioAt (((D.p r).left ≫ (f r).left) ≫ a) (c r) _ k = _
  simp only [Category.assoc]
  rw [← ratioAt_comp _ _ (ht r) k (D.p r).left hh, hr]
  rfl

def modelVars (B : Fin 3 → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    (x : ∀ r, I → B r) (k : I) : Γ((factor (K := K) B 1).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (B 1))).inv (x 1 k)

include ht hr in
theorem model_cross (e : fieldSource K ⟶ factor (K := K) B 1) (he : e ≫ f 1 = 1)
    (hg : Function.Surjective (MvPolynomial.aeval (R := K)
      (modelVars (K := K) B x)))
    (k l : I) :
    D.coord x (0,k) * D.coord x (2,l) - D.coord x (0,l) * D.coord x (2,k) ∈
      Ideal.span (Set.range fun j => D.coord x (1,j) - algebraMap K Γ(D.T.left, ⊤)
        ((Scheme.ΓSpecIso (.of K)).hom (e.left.appTop
          ((Scheme.ΓSpecIso (.of (B 1))).inv (x 1 j))))) := by
  let _ := D.affine
  let _ : IsAffine (factor (K := K) B 1).left := by
    change IsAffine (Spec (.of (B 1)))
    infer_instance
  have h : (D.p 0 ≫ f 0) * (D.p 1 ≫ f 1) = D.p 2 ≫ f 2 :=
    congrArg Additive.toMul D.addition
  have h' := graph_cross_mem a (D.p 0 ≫ f 0) (D.p 2 ≫ f 2) (D.p 1) (f 1) e he h
    (modelVars (K := K) B x) hg (c 0) (c 2)
    (model_top D a c ht 0) (model_top D a c ht 2) k l
  rw [model_coord D a c x ht hr 0 k, model_coord D a c x ht hr 2 l,
    model_coord D a c x ht hr 0 l, model_coord D a c x ht hr 2 k] at h'
  exact h'

end
end Q484.AddFibre



