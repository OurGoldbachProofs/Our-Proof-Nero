import Q473Plus.Surface.ActionLog
import Q473Plus.Surface.RationalOperator

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

abbrev SurfaceEnd (p : ℕ) [Fact p.Prime] :=
  (Fin 4 → ℚ_[p]) →L[ℚ_[p]] (Fin 4 → ℚ_[p])

set_option maxHeartbeats 900000 in
theorem actual_log (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (A : AbelianVariety K) (B : LayerCoordinates p (Fin 4) A.Points)
    (ρ : (LayerCoordinates.representation (Gal K) B).range →* (SurfaceEnd p)ˣ)
    (U : Subgroup (SurfaceEnd p)ˣ)
    (lower : U ≤ ρ.range.topologicalClosure)
    (upper : ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ)
    (D t c a b v w : ℤ_[p]) (r : ℕ) (pos : 0 < r)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w)
    (small : ∀ x ∈ (scaledF D t c a b p r).map (rationalOperator p),
      x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (left : ∀ x ∈ (scaledF D t c a b p r).map (rationalOperator p), matrixLog hr (exp x) = x)
    (mem : ∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
      ∃ x ∈ (scaledF D t c a b p r).map (rationalOperator p), exp x = g.val)
    (n : ℕ) (M : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (inc : closedLayer U (n+1) ≤ U)
    (image : (fun g : (SurfaceEnd p)ˣ => matrixLog hr g.val) ''
      (closedLayer U (n+1) : Set (SurfaceEnd p)ˣ) = (M.map (rationalOperator p) : Set (SurfaceEnd p)))
    (coord : ∀ (i : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range (n+1)) X,
      (ρ (i.val⁻¹)).val (rationalVector p (E X).val) =
        rationalVector p (E (integralTranspose (LayerCoordinates.representation (Gal K) B).range
          (n+1) i X)).val) :
    ∃ log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range (n+1) →
        Matrix (Fin 4) (Fin 4) ℤ_[p],
      Submodule.span ℤ_[p] (Set.range log) = M ∧
      ∀ i X, ∃ f : ℕ → Fin 4 → ℤ_[p],
      HasSum f ((E (integralTranspose (LayerCoordinates.representation (Gal K) B).range
        (n+1) i X - X)).val - log i *ᵥ (E X).val) ∧
      ∀ k : ℕ, (Nat.factorial (k+2) : ℤ_[p]) • f k = (log i)^(k+2) *ᵥ (E X).val := by
  letI : ContinuousSMul ℤ_[p] (SurfaceEnd p) := by
    constructor
    have hc : Continuous (fun z : ℤ_[p] × SurfaceEnd p => (z.1 : ℚ_[p])) :=
      continuous_subtype_val.comp continuous_fst
    change Continuous (fun z : ℤ_[p] × SurfaceEnd p => (z.1 : ℚ_[p]) • z.2)
    exact hc.smul continuous_snd
  obtain ⟨l,span,act⟩ := surface_action_log hr (rationalOperator p) (rationalOperator_inj p)
    ρ U lower upper D t c a b r pos small left mem n M inc image (rationalVector p)
    (rationalVector_continuous p) (rationalVector_inj p)
    (fun X => ContinuousLinearMap.apply ℚ_[p] (Fin 4 → ℚ_[p]) (rationalVector p X))
    rationalOperator_pow
  refine ⟨l,span,?_⟩
  intro i X
  rw [map_sub]
  exact act i (E X).val _ (coord i X)

end Q473Plus.Surface


