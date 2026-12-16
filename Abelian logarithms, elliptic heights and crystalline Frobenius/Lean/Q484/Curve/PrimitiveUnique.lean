import Q484.Curve.IntegralPrimitive
import Q484.Geometry.CurveLog

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 1600000

variable {L : Type} [NontriviallyNormedField L] [CharZero L]

private theorem primitive_ray_limit {G W : Type*} [AddCommGroup G] [NormedAddCommGroup W]
    [NormedSpace L W] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (exp : W → G) (t : G → W) (hzero : exp 0 = 0) (ht : t 0 = 0)
    (hadd : ∀ᶠ z in 𝓝 (0 : W × W), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L W) 0) :
    ∀ᶠ z in 𝓝 (0 : W), ParameterLimit (K := L) p t (exp z) z := by
  obtain ⟨_,_,hc,integral⟩ := local_norm p L
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp hadd
  filter_upwards [Metric.ball_mem_nhds (0 : W) (half_pos hr)] with z hz
  have hz' : ‖z‖ < r / 2 := by simpa [Metric.mem_ball] using hz
  have small (u : L) (hu : ‖u‖ < 2) : ‖u • z‖ < r := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt (by linarith)
  have hline : HasDerivAt (fun u : L => u • z) z 0 := by
    simpa using (hasDerivAt_id' (0 : L)).smul_const z
  have hd' : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L W) ((0 : L) • z) := by
    simpa using hd
  have hcurve (u v : L) (hu : ‖u‖ < 2) (hv : ‖v‖ < 2) :
      exp ((u + v) • z) = exp (u • z) + exp (v • z) := by
    rw [add_smul]
    have hdist : dist (u • z, v • z) (0 : W × W) < r := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (small u hu) (small v hv)
    exact ha hdist
  simpa only [one_smul] using parameterLimit_on_curve p (Fact.out : p.Prime).pos hc integral
    t (fun u : L => exp (u • z)) z (by simp [hzero,ht]) (hd'.comp_hasDerivAt 0 hline)
    2 (by norm_num) hcurve 1 (by simp)

variable {K : Type} [Field K] [Algebra K L] {A : AbelianVariety K}
  {E : VectorExtension A} {d : ℕ} {C : E.parameters (Fin d)}
  {V : Type*} [AddCommGroup V] [Module L V] {x : L → E.ambientPoints L}
  {T : (Fin d → L) →ₗ[L] V} {c : V} {f g : L → V}

theorem ambient_inverse_unique (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (good : E.goodParameters C)
    {a b : (Fin d → L) → E.ambientPoints L}
    {u v : (Fin d → L) → (Fin d → L)}
    (ha : a 0 = 0) (hb : b 0 = 0)
    (haa : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), a (z.1 + z.2) = a z.1 + a z.2)
    (hbb : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), b (z.1 + z.2) = b z.1 + b z.2)
    (hda : HasFDerivAt (E.ambientCoord C ∘ a) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (hdb : HasFDerivAt (E.ambientCoord C ∘ b) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (hu : AnalyticAt L u 0) (hv : AnalyticAt L v 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (ha' : ∀ᶠ y in 𝓝 0, a (u (E.ambientCoord C y)) = y)
    (hb' : ∀ᶠ y in 𝓝 0, b (v (E.ambientCoord C y)) = y) :
    (u ∘ E.ambientCoord C) =ᶠ[𝓝 (0 : E.ambientPoints L)] (v ∘ E.ambientCoord C) := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  have hz : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    rw [← map_zero i, E.ambientCoord_extend]
    funext j
    rw [VectorExtension.parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K L) (good.1 j)).trans (map_zero _)
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have ht : Tendsto (E.ambientCoord C : E.ambientPoints L → _) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (E.ambientCoord_continuousAt C 0 he).tendsto
  have htu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
  have htv : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [hv0] using hv.continuousAt.tendsto
  filter_upwards [ha', hb',
    (htu.comp ht).eventually (primitive_ray_limit p a _ ha hz haa hda),
    (htv.comp ht).eventually (primitive_ray_limit p b _ hb hz hbb hdb)] with z h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 h4
  rw [h1] at h3
  rw [h2] at h4
  exact parameterLimit_unique p _ _ h3 h4

theorem ambientLogPrimitive_unique (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (good : E.goodParameters C)
    (hx : Tendsto (fun z => x z - x 0) (𝓝 0) (𝓝 0))
    (hf : ambientLogPrimitive E C x T c f) (hg : ambientLogPrimitive E C x T c g) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨a,u,_,ha,haa,hda,_,hu,hu0,ha',_,hf'⟩ := hf
  obtain ⟨b,v,_,hb,hbb,hdb,_,hv,hv0,hb',_,hg'⟩ := hg
  have he := ambient_inverse_unique p good ha hb haa hbb hda hdb hu hv hu0 hv0 ha' hb'
  filter_upwards [hx.eventually he] with z hz
  rw [hf',hg']
  exact congrArg (fun w => c + T w) hz

end Q484.Curve
