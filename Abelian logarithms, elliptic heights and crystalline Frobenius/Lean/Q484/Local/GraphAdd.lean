import Q484.Local.GraphChart

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
attribute [local instance] chartAlgebra

universe u
variable {K : Type u} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (D : RegularChart A d σ)
    (hC : IsAffineOpen C.U) (hD : IsAffineOpen D.U)

set_option maxHeartbeats 900000

def graphAddOver :
    Over.mk (chartBase K (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ⟶ A :=
  (chartPull (Algebra.TensorProduct.includeLeft :
    Γ(A.left, C.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ≫ affineChartPoint C hC) *
  (chartPull (Algebra.TensorProduct.includeRight :
    Γ(A.left, D.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ≫ affineChartPoint D hD)

def graphAdd : Spec (.of (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ⟶ A.left :=
  (graphAddOver C D hC hD).left

set_option backward.isDefEq.respectTransparency false in
theorem graphAdd_points (x z : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hz : pointSupport A z ∈ D.U) :
    Spec.map (CommRingCat.ofHom (graphTensorEval C D x z hx hz).toRingHom) ≫
      graphAdd C D hC hD = (x * z).left := by
  let ev := graphTensorEval C D x z hx hz
  let t : fieldSource K ⟶ Over.mk (chartBase K (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom ev.toRingHom)) (by
      change Spec.map (CommRingCat.ofHom ev.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K _)) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext a
      exact ev.commutes a)
  suffices h : t ≫ graphAddOver C D hC hD = x * z from
    congrArg (fun u : fieldSource K ⟶ A => u.left) h
  unfold graphAddOver
  rw [MonObj.comp_mul]
  congr 1
  · apply Over.OverMorphism.ext
    exact chartSpec_eval C hC (Algebra.TensorProduct.includeLeft :
      Γ(A.left, C.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ev x hx
      (fun a => by simp [ev, graphTensorEval])
  · apply Over.OverMorphism.ext
    exact chartSpec_eval D hD (Algebra.TensorProduct.includeRight :
      Γ(A.left, D.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ev z hz
      (fun a => by simp [ev, graphTensorEval])

end
end Q484.Local
