import Q484.Arch.ExponentialCover

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
    [T2Space (E.ambientPoints ℂ)] [LocallyCompactSpace (E.ambientPoints ℂ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
set_option maxHeartbeats 2800000

theorem complexExponential.analyticLiftZero (h : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (s : W → E.ambientPoints ℂ) (x : W) (hs : ContinuousAt s x) (hz : s x = 0)
    (han : AnalyticAt ℂ (fun y => E.ambientCoord C (s y)) x) :
    ∃ l : W → Fin n → ℂ, AnalyticAt ℂ l x ∧ l x = 0 ∧
      ∀ᶠ y in 𝓝 x, exp (e (l y)) = s y := by
  have := E.ambientTopologicalAddGroup ℂ
  let t := baseCoordinates ℂ C good
  let a : (Fin n → ℂ) →+ E.ambientPoints ℂ := exp.comp t.symm.toLinearMap.toAddMonoidHom
  have hc : Continuous a := h.continuous t
  have ha : Function.Surjective a := onto.comp t.symm.surjective
  have ho := complexExp_isOpenMap a hc ha
  obtain ⟨w, hw, hw0, _, hl, _⟩ := h.inverse C good t (fun _ => rfl)
  let P := {v | w (E.ambientCoord C (a v)) = v}
  have hp : P ∈ 𝓝 (0 : Fin n → ℂ) := hl
  have hi : a '' P ∈ 𝓝 (s x) := by
    rw [hz, ← map_zero a]
    exact ho.image_mem_nhds hp
  have hzero : E.ambientCoord C (s x) = 0 := by
    rw [hz, ← map_zero (restrictPoints E.total (fieldPointArrow K ℂ)), E.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K ℂ) (good.1 i)).trans (map_zero _)
  let r := (t.symm.trans e.symm).toLinearMap.toContinuousLinearMap
  have hm : AnalyticAt ℂ (fun y => w (E.ambientCoord C (s y))) x :=
    hw.comp_of_eq han hzero
  refine ⟨fun y => r (w (E.ambientCoord C (s y))), (r.analyticAt _).comp hm, ?_, ?_⟩
  · change r (w (E.ambientCoord C (s x))) = 0
    rw [hzero, hw0, map_zero]
  · filter_upwards [hs.preimage_mem_nhds hi] with y hy
    obtain ⟨v, hv, he⟩ := hy
    change exp (e (e.symm (t.symm (w (E.ambientCoord C (s y)))))) = s y
    rw [e.apply_symm_apply, ← he]
    change w (E.ambientCoord C (a v)) = v at hv
    rw [hv]
    rfl

theorem complexExponential.analyticLift (h : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (s : W → E.ambientPoints ℂ) (x : W) (hs : ContinuousAt s x)
    (han : AnalyticAt ℂ (fun y => E.ambientCoord C (s y - s x)) x) :
    ∃ l : W → Fin n → ℂ, AnalyticAt ℂ l x ∧ ∀ᶠ y in 𝓝 x, exp (e (l y)) = s y := by
  have := E.ambientTopologicalAddGroup ℂ
  obtain ⟨v, hv⟩ := onto (s x)
  obtain ⟨l, hl, _, he⟩ := h.analyticLiftZero onto C good e (fun y => s y - s x)
    x (hs.sub continuousAt_const) (sub_self _) han
  refine ⟨fun y => l y + e.symm v, hl.add analyticAt_const, ?_⟩
  filter_upwards [he] with y hy
  rw [map_add, e.apply_symm_apply, map_add, hy, hv, sub_add_cancel]

end Q484.Arch
