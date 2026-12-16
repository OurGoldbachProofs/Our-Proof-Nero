import Q484.Geometry.GlobalCover
import Q484.Geometry.LocalExpAll
import Q484.Geometry.LocalExpImage
import Q484.Geometry.LocalExpLimit

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d b : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (B : E.parameters (Fin b))

variable [CharZero L] [CompleteSpace L] [CharZero K] [Algebra.IsAlgebraic ℚ K]

set_option maxHeartbeats 1000000 in
include good in
theorem log_linear_of_derivative (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (exp : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ exp) 0)
    (T : (Fin d → L) →L[L] (Fin b → L)) (hT : HasFDerivAt (E.ambientCoord B ∘ exp) T 0)
    (hB : E.ambientCoord B (0 : E.ambientPoints L) = 0)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (log' : E.points →+ (Fin b → L)) (hn' : E.normalizedLog p B log')
    (x : E.points) : log' x = T (log x) := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨_,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hnorm' : ∀ y, ParameterLimit (K := L) p (E.ambientCoord B ∘ i) y (log' y) := by
    rw [show E.ambientCoord B ∘ i = E.parameterValues B from funext (E.ambientCoord_extend B)]
    exact hn'
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hder log hnorm
  have hw := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord B) hB T hT log' hnorm'
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj han hder _ (hv.and hw)
  obtain ⟨H,ho,hsub⟩ := E.regular_open_subgroup_basis p L C good _ him
  obtain ⟨m,hm,hx⟩ := E.cover_open_subgroup p H ho x
  have hy : i (m • x) ∈ H := by rw [map_nsmul]; exact hx
  obtain ⟨z,⟨hz,hz'⟩,heq⟩ := hsub hy
  have e : log' (m • x) = T (log (m • x)) := by
    rw [hz' _ heq.symm, hz _ heq.symm]
    rfl
  rw [map_nsmul, map_nsmul, map_nsmul] at e
  have ez : m • (log' x - T (log x)) = 0 := by rw [smul_sub, e, sub_self]
  rw [← Nat.cast_smul_eq_nsmul L] at ez
  exact sub_eq_zero.mp ((smul_eq_zero.mp ez).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))

end
end Q484.Geometry.VectorExtension


