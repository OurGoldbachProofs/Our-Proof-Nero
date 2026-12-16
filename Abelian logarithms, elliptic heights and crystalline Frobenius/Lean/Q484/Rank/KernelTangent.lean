import Q484.Rank.KernelInf
import Q484.Rank.KernelDual
import Q484.Spread.ChartDual

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

set_option maxHeartbeats 800000 in
theorem kernel_universal_point :
    ∃ z : Spec (.of (kernelInfRing K (Fin E.degree))) ⟶ E.total.left,
      ∀ c : Fin E.degree → K, Spec.map (CommRingCat.ofHom (kernelSpecialize c)) ≫ z =
        kernelDual E c := by
  let R := kernelInfRing K (Fin E.degree)
  let T := Over.mk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.inlHom K (Module.Dual K (Fin E.degree → K)))))
  let s : Fin E.degree → Γ(T.left, ⊤) := fun i =>
    (Scheme.ΓSpecIso (.of R)).inv (TrivSqZeroExt.inr (LinearMap.proj i))
  refine ⟨(E.kernel T s).toMul.left, fun c => ?_⟩
  let g : Over.mk (dualProjection K) ⟶ T :=
    Over.homMk (Spec.map (CommRingCat.ofHom (kernelSpecialize c))) (by
      change Spec.map (CommRingCat.ofHom (kernelSpecialize c)) ≫
        Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.inlHom K (Module.Dual K (Fin E.degree → K)))) = dualProjection K
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext k
      all_goals first
        | exact congrArg TrivSqZeroExt.fst (TrivSqZeroExt.map_inl (Module.Dual.eval K _ c) k)
        | exact congrArg TrivSqZeroExt.snd (TrivSqZeroExt.map_inl (Module.Dual.eval K _ c) k))
  have hg (i : Fin E.degree) : g.left.appTop (s i) =
      (Scheme.ΓSpecIso (.of (DualNumber K))).inv (TrivSqZeroExt.inr (c i)) := by
    rw [← kernelSpecialize_var c i]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (kernelSpecialize c))).symm _
  have hn := E.natural g s
  rw [funext hg] at hn
  exact congrArg (fun p : schemePoints E.total (Over.mk (dualProjection K)) => p.toMul.left) hn

theorem kernel_tangent_exists (c : Fin E.degree → K) :
    ∃ v : lieSpace E.total E.origin, tangentPoint v = kernelDual E c := by
  have h := (kernelDual_iff E _ (kernelDual_base E c)).mp ⟨c,rfl⟩
  exact tangentPoint_exists _ h.1 (kernelDual_base E c)

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

set_option maxHeartbeats 800000 in
theorem kernel_tangent_linear :
    ∃ f : (Fin E.degree → K) →ₗ[K] lieSpace E.total E.origin,
      ∀ c, tangentPoint (f c) = kernelDual E c := by
  choose d hd using kernel_tangent_exists E
  obtain ⟨z,hz⟩ := kernel_universal_point E
  obtain ⟨φ,hφ⟩ := kernelInf_factor E.origin z (by
    rw [hz]
    exact ((kernelDual_iff E _ (kernelDual_base E 0)).mp ⟨0,rfl⟩).1)
  have he (c : Fin E.degree → K) (a : Lie.localRing E.total E.origin) :
      Lie.eval E.total E.origin (d c) a = (φ a).snd c := by
    have hp : CommRingCat.ofHom (lieDualPoint (d c)) =
        φ ≫ CommRingCat.ofHom (kernelSpecialize c) := by
      apply Spec.map_injective
      apply (cancel_mono (E.total.left.fromSpecStalk (pointSupport E.total E.origin))).mp
      rw [Spec.map_comp, Category.assoc, hφ, hz]
      exact hd c
    exact (congrArg (fun g : Lie.localRing E.total E.origin ⟶ CommRingCat.of (DualNumber K) =>
      (g a).snd) hp).trans (kernelSpecialize_snd c (φ a))
  refine ⟨{ toFun := d, map_add' := ?_, map_smul' := ?_ }, hd⟩
  · intro c b
    apply Derivation.ext
    intro a
    change Lie.eval E.total E.origin (d (c+b)) a =
      Lie.eval E.total E.origin (d c) a + Lie.eval E.total E.origin (d b) a
    rw [he, he, he, map_add]
  · intro k c
    apply Derivation.ext
    intro a
    change Lie.eval E.total E.origin (d (k • c)) a = k • Lie.eval E.total E.origin (d c) a
    rw [he, he, map_smul]

end
end Q484.Rank
