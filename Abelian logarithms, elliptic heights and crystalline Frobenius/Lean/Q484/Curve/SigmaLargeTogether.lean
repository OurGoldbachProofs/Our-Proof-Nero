import Q484.Curve.SigmaSimpleProjection
import Q484.Curve.SigmaFieldAction
import Q484.Curve.SigmaFieldActionMap
import Q484.Curve.LargeMatrixTogether

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
variable {F E D M σ : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    {g : ℕ} (m n : ℕ) [NeZero n] (a : σ → ℕ)
    (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin g → F))

theorem sigmaLargeExtend (s : σ) (u : Module.End F (Fin g → F))
    (C : Matrix (Fin n) (Fin n) F)
    (h : ∀ x, simpleProjection a T s (u x) = C * simpleProjection a T s x)
    (y : Fin g → ℂ) :
    simpleProjectionL ℂ a T s ((LinearMap.toMatrix' u).map (algebraMap F ℂ) *ᵥ y) =
      C.map (algebraMap F ℂ) * simpleProjectionL ℂ a T s y := by
  let f := Matrix.toLin' ((LinearMap.toMatrix' u).map (algebraMap F ℂ))
  have basis (k : Fin g) :
      simpleProjectionL ℂ a T s (f (Pi.single k 1)) =
        C.map (algebraMap F ℂ) * simpleProjectionL ℂ a T s (Pi.single k 1) := by
    have he : f (Pi.single k 1) = fun i => algebraMap F ℂ (u (Pi.single k 1) i) := by
      funext i
      simp [f,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.single_apply,
        LinearMap.toMatrix'_apply]
    rw [he]
    ext i j
    rw [simpleProjectionL_algebraic,h]
    simp only [Matrix.mul_apply,map_sum,map_mul,Matrix.map_apply,simpleProjectionL_single]
  change simpleProjectionL ℂ a T s (f y) = _
  have hy : y = ∑ k, y k • (Pi.single k 1 : Fin g → ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hy]
  simp only [map_sum,map_smul,basis,Matrix.mul_sum,Matrix.mul_smul]

theorem sigmaLargePeriod (s : σ)
    (period : M →ₗ[ℚ] (Fin g → ℂ))
    (span : Submodule.span ℂ (Set.range period) = ⊤) :
    Submodule.span ℂ (Set.range (((simpleProjectionL ℂ a T s).restrictScalars ℚ).comp period)) =
      ⊤ := by
  let p := simpleProjectionL ℂ a T s
  change Submodule.span ℂ (Set.range (p ∘ period)) = ⊤
  rw [Set.range_comp,← Submodule.map_span,span,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (simpleProjectionL_surjective ℂ a T s)

theorem sigmaLargeTogether
    (inc : D →ₐ[ℚ] sigmaFieldSpace m n a ρ (simpleProjection a T))
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (compat : ∀ d s x, simpleProjection a T s (ρ (inc d).val x) =
      W ((1 : F) ⊗ₜ[ℚ] d) s * simpleProjection a T s x)
    (period : M →ₗ[ℚ] (Fin g → ℂ))
    (span : Submodule.span ℂ (Set.range period) = ⊤)
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)
    (hm : finrank ℚ M = 2*g) {I : Type*} [Nonempty I] (s : I → σ)
    (hs : ∀ i, m*n < a (s i)) (hmax : ∀ i, g*n < a (s i)*finrank ℚ D)
    (u : sigmaFieldSpace m n a ρ (simpleProjection a T)) :
    ∃ d : D, ∀ i x, simpleProjection a T (s i) (ρ u.val x) =
      simpleProjection a T (s i) (ρ (inc d).val x) := by
  let S := sigmaFieldSpace m n a ρ (simpleProjection a T)
  letI : Module S M := Module.compHom M S.val.toRingHom
  let e : F →ₐ[ℚ] ℂ := (algebraMap F ℂ).toRatAlgHom
  let r := fun i => sigmaFieldAction m n a ρ (simpleProjection a T) (s i) (hs i)
    (simpleProjection_surjective a T (s i))
  let π := fun i => ((simpleProjectionL ℂ a T (s i)).restrictScalars ℚ).comp period
  have act (i : I) (v : S) (x : M) :
      π i (v • x) = (e.mapMatrix.comp (r i)) v * π i x := by
    change simpleProjectionL ℂ a T (s i) (period (v.val • x)) = _
    rw [nat]
    exact sigmaLargeExtend n a T (s i) (ρ v.val) (r i v)
      (sigmaFieldAction_apply m n a ρ _ _ (hs i) (simpleProjection_surjective a T (s i)) v)
      (period x)
  have spanD (i : I) :
      Submodule.span ℂ (Set.range ((e.mapMatrix.comp (r i)).comp inc)) = ⊤ :=
    sigmaFieldActionMap_span e inc (r i) (sigmaFieldAction_span m n a ρ _ _ (hs i)
      (simpleProjection_surjective a T (s i)) inc W (fun d => compat d (s i)))
  obtain ⟨d,hd⟩ := largeMatrixTogether (a := fun i => a (s i)) inc
    (fun i => e.mapMatrix.comp (r i)) π act hm hmax spanD
    (fun i => sigmaLargePeriod n a T (s i) period span) u
  refine ⟨d,fun i x => ?_⟩
  have he : r i u = r i (inc d) := by
    ext j k
    apply e.injective
    exact congrArg (fun B => B j k) (hd i)
  rw [sigmaFieldAction_apply m n a ρ _ _ (hs i) (simpleProjection_surjective a T (s i)) u,
    sigmaFieldAction_apply m n a ρ _ _ (hs i) (simpleProjection_surjective a T (s i)) (inc d)]
  exact congrArg (fun B => B * simpleProjection a T (s i) x) he

end
end Q484.Curve
