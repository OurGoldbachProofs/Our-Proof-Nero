import Q484.Curve.LocalInverseAdditive
import Q484.Geometry.AmbientGroup
import Q484.Curve.TranslatedDerivative

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
  [CharZero L] [Algebra K L] {d : ℕ} {A : AbelianVariety K}

set_option maxHeartbeats 2000000 in
theorem ambient_open_log (E : VectorExtension A) (C : E.parameters (Fin d))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log) :
    ∃ (U : AddSubgroup (E.ambientPoints L)) (t : E.ambientPoints L → Fin d → L)
      (exp : (Fin d → L) → E.ambientPoints L),
      IsOpen (U : Set (E.ambientPoints L)) ∧ (∀ x ∈ U, ∀ y ∈ U, t (x+y) = t x + t y) ∧
      ContinuousAt t 0 ∧ (∀ y, restrictPoints E.total (fieldPointArrow K L) y ∈ U →
        t (restrictPoints E.total (fieldPointArrow K L) y) = log y) ∧
      (∀ x ∈ U, exp (t x) = x) ∧ (∀ᶠ z in 𝓝 0, t (exp z) = z) ∧
      ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
      AnalyticAt L (E.ambientCoord C ∘ exp) 0 ∧
      ∃ w : (Fin d → L) → (Fin d → L), AnalyticAt L w 0 ∧ w 0 = 0 ∧ t = w ∘ E.ambientCoord C := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨exp, he, h0, ha, hd, han⟩ := E.local_exp_all p L C good
  obtain ⟨_, ultra, hp, integral⟩ := local_norm p L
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
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hp integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hd log hnorm
  have hz : (E.ambientCoord C ∘ exp) 0 = 0 := by rw [Function.comp_apply,h0,ht0]
  have hs : HasStrictFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 := by
    rw [← hd.fderiv]; exact (han C).hasStrictFDerivAt
  obtain ⟨w, hw, hw0, hr, hright, hwA⟩ := inverse_coordinates hz hs
  obtain ⟨_,_,hl,_⟩ := chart_inverse_of_composite exp (E.ambientCoord C) w he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj hw hw0 hr
  let t := w ∘ (E.ambientCoord C : E.ambientPoints L → Fin d → L)
  have ht : ContinuousAt t 0 :=
    ContinuousAt.comp (by rw [ht0]; exact hw) (E.ambientCoord_continuousAt C 0 hdom)
  have ht0' : t 0 = 0 := by simp only [t,Function.comp_apply,ht0,hw0]
  have tend : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [ht0'] using ht.tendsto
  have left : ∀ᶠ x in 𝓝 0, exp (t x) = x := hl
  have right : ∀ᶠ z in 𝓝 0, t (exp z) = z := hright
  obtain ⟨W,hW,sub⟩ := local_inverse_additive t exp tend left right ha
  obtain ⟨U,ho,hu⟩ := E.regular_open_subgroup_basis p L C good _
    (inter_mem hW (left.and (tend.eventually hv)))
  refine ⟨U,t,exp,ho,?_,ht,?_,fun x hx => (hu hx).2.1,right,he,h0,ha,hd,han C,w,hwA (han C),hw0,rfl⟩
  · intro x hx y hy
    exact sub x (hu hx).1 y (hu hy).1
  · intro y hy
    exact ((hu hy).2.2 y (hu hy).2.1.symm).symm

end
end Q484.Curve
