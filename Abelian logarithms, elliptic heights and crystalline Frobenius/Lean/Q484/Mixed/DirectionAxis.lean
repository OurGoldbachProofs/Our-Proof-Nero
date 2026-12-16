import Q484.AddGauss.Transport
import Q484.AddGauss.AxisUnique

open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase
open Q484.AddGauss Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
attribute [local instance] chartAlgebra pointAnalyticTopology fieldPointTopology VectorExtension.ambientTopology

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem direction_axis (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (i : Fin n) {σ : Type*} [Fintype σ]
    (V : RegularChart (ambientBase E.total L) (baseOrigin L E.origin) σ)
    (hV : IsAffineOpen V.U) (hv : V.U ≤ (Q484.TangentBase.baseChart L c).U)
    (gen : ∀ f : Γ((ambientBase E.total L).left, V.U),
      ∃ P : MvPolynomial σ L, MvPolynomial.aeval V.coord P = f) :
    ∃ b : L → schemePoints (ambientBase E.total L) (fieldSource L),
      (∀ᶠ z in 𝓝 0, b z = ambientAddEquiv E.total L (e (Pi.single i z))) ∧
      ∃ hb : ∀ z, pointSupport _ (b z).toMul ∈ V.U,
        ∀ f, HasDerivAt (fun z => chartEvaluation V (b z).toMul (hb z) f)
          (Lie.eval _ _ (baseTangentBasis L c hc i)
            ((ambientBase E.total L).left.presheaf.germ V.U _ V.he f)) 0 := by
  letI := ambientBaseFinite E.total L
  letI := ambientBaseSeparated E.total L
  let t := ambientAddEquiv E.total L
  let C := Q484.TangentBase.baseChart L c
  obtain ⟨b, _, r, hr, h0, hadd, _, _, hb, hvel, _⟩ :=
    axis p V hV V hV (baseOrigin_one L E) (baseTangentBasis L c hc i)
      (local_norm p L).2.1 (fun _ => 1) (fun _ => zero_lt_one) gen gen
  refine ⟨b, ?_, hb, fun f => (hvel f).1⟩
  have hcont : ContinuousAt b 0 := by
    rw [ContinuousAt, pointAnalyticTopology, nhds_induced, tendsto_comap_iff]
    exact curveContinuous V hV (fun z : L => ⟨(b z).toMul, hb z⟩) (fun f => (hvel f).2)
  have hder : HasDerivAt (E.ambientCoord c ∘ (t.symm ∘ b)) (Pi.single i 1) 0 := by
    have eq : E.ambientCoord c ∘ (t.symm ∘ b) =
        fun z => C.evalK (b z).toMul (hv (hb z)) :=
      funext fun z => ambient_value L E c (b z).toMul (hv (hb z))
    rw [eq]
    apply hasDerivAt_pi.mpr
    intro j
    rw [Pi.single_apply, ← baseTangentBasis_eval L c hc i j]
    let f := C.coord j
    have hp : V.U ≤ (𝟙 (ambientBase E.total L).left) ⁻¹ᵁ C.U := by simpa using hv
    have heval : (fun z => chartEvaluation C (b z).toMul (hv (hb z)) f) =
        fun z => chartEvaluation V (b z).toMul (hb z)
          (chartRestriction V C (𝟙 _) hp f) := by
      funext z
      have h := DFunLike.congr_fun (chartEvaluation_restrict V C (𝟙 _) hp (b z).toMul (hb z)) f
      simpa using h.symm
    have hg : (ambientBase E.total L).left.presheaf.germ V.U _ V.he
        (chartRestriction V C (𝟙 _) hp f) =
        (ambientBase E.total L).left.presheaf.germ C.U _ C.he f := by
      change (ambientBase E.total L).left.presheaf.germ V.U _ V.he
        (Scheme.Hom.appLE (𝟙 (ambientBase E.total L).left) C.U V.U hp f) = _
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
      exact (ambientBase E.total L).left.presheaf.germ_res_apply (homOfLE hv) _ V.he f
    have hv' := (hvel (chartRestriction V C (𝟙 _) hp f)).1
    rw [← heval, hg] at hv'
    exact hv'
  have hh : ∀ᶠ z in 𝓝 (0 : L × L),
      (t.symm ∘ b) (z.1 + z.2) = (t.symm ∘ b) z.1 + (t.symm ∘ b) z.2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : L × L) hr] with z hz
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hz
    simp only [Function.comp_apply, hadd _ _ hz.1 hz.2, map_add]
  have eq := axis_unique p E c hc e he he0 ha hd han i (t.symm ∘ b)
    ((E.ambientAddEquiv_symm_continuous L).continuousAt.comp hcont)
    (by simp [h0]) hh hder
  filter_upwards [eq] with z hz
  exact (t.apply_symm_apply (b z)).symm.trans (congrArg t hz)

end Q484.Mixed
