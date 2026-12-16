import Q484.Local.ParameterCurve
import Q484.Geometry.ExpSumAxis
import Q484.Geometry.CurveLog

open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 800000 in
theorem parameter_curve_axes (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d))
    (he : e = 1) (v : Fin d → lieSpace A e)
    (hv : ∀ i, (fun j => Lie.eval A e (v i) (C.germ j)) = Pi.single i 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx) :
    ∃ a : Fin d → K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U},
      (∀ i f, AnalyticAt K (fun z => chartEvaluation C (a i z).1 (a i z).2 f) 0) ∧
      (∀ i, (a i 0).1 = e) ∧
      let c : Fin d → K → schemePoints A (fieldSource K) :=
        fun i z => Additive.ofMul (a i z).val
      
      (∀ i, c i 0 = 0) ∧ expSum c 0 = 0 ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0,
        expSum c (z.1 + z.2) = expSum c z.1 + expSum c z.2) ∧
      (∀ i : Fin d, HasDerivAt (fun z : K => t (expSum c (Pi.single i z)))
        (Pi.single i 1) 0) ∧
      ∀ i j, AnalyticAt K (fun z : K => t (c i z) j) 0 := by
  choose r a hr ha hadd hder using fun i => parameterCurveAnalytic p C he (v i) ultra
  let c : Fin d → K → schemePoints A (fieldSource K) :=
    fun i z => Additive.ofMul (a i z).val
  have hc (i : Fin d) : c i 0 = 0 :=
    congrArg Additive.ofMul ((congrArg Subtype.val (ha i)).trans he)
  have ht' (i : Fin d) : (fun z => t (c i z)) = fun z => C.evalK (a i z).1 (a i z).2 :=
    funext fun z => ht _ (a i z).2
  refine ⟨a, (fun i f => (hder i f).2), (fun i => congrArg Subtype.val (ha i)), ?_⟩
  change (∀ i, c i 0 = 0) ∧ expSum c 0 = 0 ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0,
        expSum c (z.1 + z.2) = expSum c z.1 + expSum c z.2) ∧
      (∀ i : Fin d, HasDerivAt (fun z : K => t (expSum c (Pi.single i z)))
        (Pi.single i 1) 0) ∧
      ∀ i j, AnalyticAt K (fun z : K => t (c i z) j) 0
  refine ⟨hc, expSum_zero c hc, expSum_add c ?_, ?_, ?_⟩
  · intro i
    have h : ∀ᶠ z : K × K in 𝓝 0, ‖z.1‖ < r i ∧ ‖z.2‖ < r i := by
      have hn : ∀ᶠ x : K in 𝓝 0, ‖x‖ < r i := by
        simpa only [Metric.mem_ball, dist_zero_right] using
          (show ∀ᶠ x : K in 𝓝 0, x ∈ Metric.ball (0 : K) (r i) from Metric.ball_mem_nhds _ (hr i))
      exact ((continuous_fst.tendsto (0 : K × K)).eventually hn).and
        ((continuous_snd.tendsto (0 : K × K)).eventually hn)
    filter_upwards [h] with z hz
    exact congrArg Additive.ofMul (hadd i _ _ hz.1 hz.2)
  · intro i
    simp only [expSum_single c hc]
    rw [ht' i, ← hv i]
    exact hasDerivAt_pi.mpr fun j => (hder i (C.coord j)).1
  · intro i j
    have heval (z : K) : t (c i z) j = C.evalK (a i z).1 (a i z).2 j :=
      congrFun (congrFun (ht' i) z) j
    simp only [heval]
    exact (hder i (C.coord j)).2

end Q484.Local


