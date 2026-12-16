import Q484.Curve.AffineLinearForms
namespace Q484.Curve
open Filter Topology Module
variable {F R K L : Type} [Field F] [CommRing R] [IsDomain R] [Field K]
    [NontriviallyNormedField L] [Algebra F R] [Algebra R K] [IsFractionRing R K]
    [Algebra F K] [IsScalarTower F R K] [Algebra F L]
    {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}

theorem affineGermEval_invariant (g : L → R →ₐ[F] L) (hg : Function.Injective (g 0))
    (hd : ∀ a, DifferentiableAt L (fun z => g z a) 0)
    (B : (Fin d → F) ≃ₗ[F] V) (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (δ : Derivation F K K) (tangent : L → Fin d → L)
    (hy : ∀ k, (fun z => tangent z k) =ᶠ[𝓝 0] fun z =>
      affineGermEval g z (pull ((LinearMap.proj k).comp B.symm.toLinearMap) δ))
    (φ : Module.Dual F V) (ψ : Module.Dual L (Fin d → L))
    (h : ∀ k, ψ (Pi.single k 1) = algebraMap F L (φ (B (Pi.single k 1)))) :
    (fun z => ψ (tangent z)) =ᶠ[𝓝 0]
      fun z => affineGermEval g z (pull φ δ) := by
  let c := fun k => φ (B (Pi.single k 1))
  have hc : (∑ k, c k • ((LinearMap.proj k).comp B.symm.toLinearMap)) = φ := by
    ext v
    have he : ∑ k, B.symm v k • (Pi.single k 1 : Fin d → F) = B.symm v := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    have ht := congrArg (fun x => φ (B x)) he
    simpa [c,LinearMap.sum_apply,mul_comm] using ht
  have hs : ∑ k, c k • pull ((LinearMap.proj k).comp B.symm.toLinearMap) δ = pull φ δ := by
    simpa [LinearMap.sum_apply] using DFunLike.congr_fun (congrArg pull hc) δ
  have hy' := affineGermEval_linear g hg hd _ c tangent hy
  rw [hs] at hy'
  refine EventuallyEq.trans (Eventually.of_forall ?_) hy'
  intro z
  have he : ∑ k, tangent z k • (Pi.single k 1 : Fin d → L) = tangent z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa [h,c,mul_comm] using (congrArg ψ he).symm

end Q484.Curve
