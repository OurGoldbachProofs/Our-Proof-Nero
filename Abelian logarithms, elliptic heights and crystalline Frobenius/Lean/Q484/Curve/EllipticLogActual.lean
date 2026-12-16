import Q484.Curve.TraceLogWitness
import Q484.Geometry.GlobalCover
import Q484.Geometry.RegularBasis

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Curve
open Q484.Geometry
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {D k : Type} [Field D] [CharZero D] [IsAlgClosed D] [Algebra.IsAlgebraic ℚ D]
  [NontriviallyNormedField k] [CharZero k] [CompleteSpace k]

theorem multiplesInChart [Algebra D k] {A : AbelianVariety D}
    (E : VectorExtension A) {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (U : E.total.left.Opens) (hu : pointSupport E.total (0 : E.points).toMul ∈ U)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] k] (x : E.points) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, pointSupport E.total (m • (n • x)).toMul ∈ U := by
  let i := restrictPoints E.total (fieldPointArrow D k)
  let W := {y : E.ambientPoints k | y.toMul.left (⊥ : PrimeSpectrum k) ∈ U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := k) U
  have hpoint (y : E.points) : i y ∈ W ↔ pointSupport E.total y.toMul ∈ U := by
    change y.toMul.left ((fieldSpecMap D k) (⊥ : PrimeSpectrum k)) ∈ U ↔
      y.toMul.left (⊥ : PrimeSpectrum D) ∈ U
    rw [Subsingleton.elim ((fieldSpecMap D k) (⊥ : PrimeSpectrum k)) (⊥ : PrimeSpectrum D)]
  have hz : (0 : E.ambientPoints k) ∈ W := by
    rw [← map_zero i]
    exact (hpoint 0).mpr hu
  obtain ⟨H,ho,hs⟩ := E.regular_open_subgroup_basis p k C good W (hw.mem_nhds hz)
  obtain ⟨n,hn,hx⟩ := E.cover_open_subgroup p H ho x
  refine ⟨n,hn,fun m => (hpoint _).mp (hs ?_)⟩
  rw [map_nsmul, map_nsmul]
  exact H.nsmul_mem hx m

variable [DecidableEq D]

/- The scalar logarithm is determined by the regular coordinate on the identity chart.
No compatibility outside the chart is needed. -/
set_option maxHeartbeats 1200000 in
theorem ellipticLogActual (E : AbelianVariety D) (t : E.points ≃+ (descentCurve D).Point)
    (C : E.parameters (Fin 1)) (good : E.goodParameters C)
    (compat : ∀ (x : E.points) (hx : pointSupport E.variety x.toMul ∈ C.U),
      C.evalK x.toMul hx 0 = ellipticParameter (t x))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] k] (emb : D →+* k) :
    ∃ logE : (descentCurve D).Point →+ k,
      ∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (logE x) := by
  letI : Algebra D k := emb.toAlgebra
  obtain ⟨log,hnorm,_⟩ := E.exists_unique_normalizedLog (L := k) p C good
  let f : (descentCurve D).Point →+ k := {
    toFun := fun x => log (t.symm x) 0
    map_zero' := by simp
    map_add' := by intros; simp }
  refine ⟨f,fun x => ?_⟩
  obtain ⟨n,hn,h⟩ := hnorm (t.symm x)
  obtain ⟨r,hr,hm⟩ := multiplesInChart (k := k) E.trivialExtension C
    (E.trivial_goodParameters C good) C.U C.he p (t.symm x)
  refine ⟨r*n, Nat.mul_pos hr hn, fun m hpos => ?_⟩
  have ht := (tendsto_pi_nhds.mp (h (m*r) (Nat.mul_pos hpos hr))) 0
  rw [Nat.mul_assoc m r n] at ht
  change Tendsto _ _ (𝓝 ((m*(r*n)) • (log (t.symm x) 0)))
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  have hd : pointSupport E.variety ((p^a) • ((m*(r*n)) • t.symm x)).toMul ∈ C.U := by
    simpa only [← mul_smul, show p^a * (m*(r*n)) = (p^a*m*n)*r by ring] using hm (p^a*m*n)
  simp only [Pi.smul_apply, AbelianVariety.parameterValues, dif_pos hd,
    compat _ hd, map_nsmul, AddEquiv.apply_symm_apply, Function.comp_apply]
  rfl

end
end Q484.Curve

