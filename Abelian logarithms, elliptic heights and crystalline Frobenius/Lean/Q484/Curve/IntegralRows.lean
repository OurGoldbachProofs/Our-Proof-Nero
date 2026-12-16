import Q484.Curve.IntegralPrimitive

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L]
  [CompleteSpace L] [CharZero L] [Algebra F L] {d : ℕ} {A : AbelianVariety F}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace L V]

set_option maxHeartbeats 1000000 in
theorem integral_rows (E : VectorExtension A) (C : E.parameters (Fin d))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (x : L → E.ambientPoints L)
    (hc : Tendsto (fun z => x z - x 0) (𝓝 0) (𝓝 0))
    (hx : AnalyticAt L (fun z => E.ambientCoord C (x z - x 0)) 0)
    (T : (Fin d → L) →L[L] V) (c : V)
    (tangent : L → Fin d → L) (ω : L → L)
    (ht : ∀ᶠ z in 𝓝 0, HasDerivAt (fun y => E.ambientCoord C (x y - x z))
      (ω z • tangent z) z)
    {J : Type*} (a : J → ℕ) (B : J → Type*) (R : ∀ j, B j → V →ₗ[L] (Fin (a j) → L))
    (ev : L → K → L) (form : ∀ j, B j → Fin (a j) → K)
    (hform : ∀ j b k, (fun z => R j b (T (tangent z)) k) =ᶠ[𝓝 0]
      fun z => ev z (form j b k)) :
    ∃ f : L → V, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive E C x T.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ y, restrictPoints E.total (fieldPointArrow F L) y = x z - x 0 →
        f z = c + T (log y))) ∧
      ∀ j b k, (fun z => R j b (deriv f z) k) =ᶠ[𝓝 0]
        fun z => ω z * ev z (form j b k) := by
  obtain ⟨g,hg,h0,hprim,hlog,hder⟩ := integral_primitive E C p good log hn x hc hx
  let f := fun z => c + T (g z)
  refine ⟨f, analyticAt_const.add ((T.analyticAt _).comp hg), by simp [f,h0], ⟨?_,?_⟩, ?_⟩
  · obtain ⟨exp,w,he,he0,ha,hd,hc',hw,hw0,hl,hr,hg'⟩ := hprim
    refine ⟨exp,w,he,he0,ha,hd,hc',hw,hw0,hl,hr,?_⟩
    intro z
    simp [f,hg' z]
  · filter_upwards [hlog] with z hz
    intro y hy
    simp only [f, hz y hy]
  intro j b k
  filter_upwards [hg.eventually_analyticAt, hder, ht, hform j b k] with z hz hd hu he
  have hf : HasDerivAt f (T (deriv g z)) z :=
    (T.hasFDerivAt.comp_hasDerivAt z hz.differentiableAt.hasDerivAt).const_add c
  rw [hf.deriv, hd.unique hu, map_smul, map_smul, Pi.smul_apply, he, smul_eq_mul]

end
end Q484.Curve

