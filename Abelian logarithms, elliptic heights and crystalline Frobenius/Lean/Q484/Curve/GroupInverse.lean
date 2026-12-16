import Q484.Local.RegularTransport
import Q484.Local.AmbientFinite
import Q484.Geometry.BaseTopology
import Q484.Geometry.Statement
import Q484.TangentBase.Good

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry Q484.TangentBase Q484.Local
open scoped CategoryTheory.MonObj Classical

namespace Q484.Curve
noncomputable section
attribute [local instance] pointAnalyticTopology AbelianVariety.ambientTopology

section
variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    (A : AbelianVariety K) {ρ : Type} [Fintype ρ] (C : A.parameters ρ)

def groupCoord (x : A.pointsOver L) : ρ → L :=
  if h : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U then C.eval x.toMul h else 0

theorem groupCoord_continuousAt (x : A.pointsOver L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    ContinuousAt (groupCoord A C) x := by
  apply continuousAt_pi.mpr
  intro i
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp hV
  have hset : IsOpen {y : A.pointsOver L | ∃ h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      C.eval y.toMul h i ∈ W} :=
    fieldPoint_isOpen (A := A.variety) (L := L) C.U (C.coord i) W ho
  have hxm : C.eval x.toMul hx i ∈ W := by
    change groupCoord A C x i ∈ W at hm
    simpa only [groupCoord, dite_eq_left hx] using hm
  apply Filter.mem_of_superset (hset.mem_nhds (show x ∈ _ from ⟨hx,hxm⟩))
  intro y hy
  obtain ⟨h,hh⟩ := hy
  change groupCoord A C y i ∈ V
  rw [groupCoord, dite_eq_left h]
  exact hw hh

end

section
variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]
    (A : AbelianVariety K) {ρ : Type} [Fintype ρ]
    (C : A.parameters ρ)

theorem groupCoord_value (x : fieldSource L ⟶ ambientBase A.variety L)
    (hx : pointSupport (ambientBase A.variety L) x ∈ (Q484.TangentBase.baseChart L C).U) :
    groupCoord A C ((ambientAddEquiv A.variety L).symm (Additive.ofMul x)) =
      (Q484.TangentBase.baseChart L C).evalK x hx := by
  obtain ⟨y, rfl⟩ := (ambientPointEquiv A.variety L).surjective x
  change groupCoord A C ((ambientAddEquiv A.variety L).symm
    (ambientAddEquiv A.variety L (Additive.ofMul y))) =
    (Q484.TangentBase.baseChart L C).evalK (ambientBasePoint y) hx
  have hy := (baseChart_mem L C y).mp hx
  rw [AddEquiv.symm_apply_apply]
  unfold groupCoord
  split
  · exact funext fun i => (baseChart_eval L C y hy hx i).symm
  · rename_i h
    exact (h hy).elim

theorem groupOrigin_one : baseOrigin L A.origin = 1 := by
  have h : fieldPointArrow K L ≫ A.origin = 1 :=
    MonObj.comp_one (M := A.variety) (fieldPointArrow K L)
  unfold baseOrigin
  rw [h]
  exact congrArg Additive.toMul (map_zero (ambientAddEquiv A.variety L))

end

set_option maxHeartbeats 800000 in
theorem groupInverse (p : ℕ) [Fact p.Prime]
    {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] {d : ℕ}
    (A : AbelianVariety K) (C : A.parameters (Fin d))
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (good : A.goodParameters C) :
    ∃ s : (Fin d → L) → A.pointsOver L, ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : A.pointsOver L), s (groupCoord A C x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → L), groupCoord A C (s x) = x) ∧
      AnalyticAt L (fun z : (Fin d → L) × (Fin d → L) => groupCoord A C (s z.1 + s z.2)) 0 ∧
      AnalyticAt L (fun x : Fin d → L => groupCoord A C (-s x)) 0 := by
  let _ := ambientBaseFinite A.variety L
  let _ := ambientBaseSeparated A.variety L
  exact regularTransport p (Q484.TangentBase.baseChart L C) (groupOrigin_one L A) ultra
    (ambientAddEquiv A.variety L) (A.ambientAddEquiv_continuous L)
    (A.ambientAddEquiv_symm_continuous L) (groupCoord A C) (groupCoord_value L A C)
    (baseChart_good L C good)


theorem localFlowOfAxes {K G : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [AddCommGroup G] [TopologicalSpace G] {d : ℕ}
    (E : (Fin d → K) → G) (t : G → (Fin d → K))
    (hE : ContinuousAt E 0) (hE0 : E 0 = 0)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn t U)
    (hadd : ∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2)
    (hg : AnalyticAt K (t ∘ E) 0)
    (axes : ∀ i : Fin d, HasDerivAt (fun z : K => t (E (Pi.single i z)))
      (Pi.single i 1) 0) :
    ∃ l : G → (Fin d → K), ContinuousAt E 0 ∧ E 0 = 0 ∧ ContinuousAt l 0 ∧ l 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : G), E (l x) = x) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → K), l (E z) = z) ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2) := by
  have hz : (t ∘ E) 0 = 0 := by rw [Function.comp_apply, hE0, ht0]
  obtain ⟨w,hw,hw0,hr,hl,_⟩ := inverse_coordinates hz
    (strictFDerivAt_of_axes _ hg axes)
  obtain ⟨_,_,hst,_⟩ := chart_inverse_of_composite E t w hE hE0 ht ht0 hinj hw hw0 hr
  exact ⟨w ∘ t, hE, hE0, ContinuousAt.comp (by rw [ht0]; exact hw) ht,
    by rw [Function.comp_apply,ht0,hw0], hst, hl, hadd⟩

attribute [local instance] chartAlgebra fieldPointTopology

section
variable {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]

attribute [local instance] pointAnalyticTopology

set_option maxHeartbeats 1000000 in
theorem affineGroupFlow (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : Fin d → lieSpace A e)
    (hv : ∀ i, (fun j => Lie.eval A e (v i) (C.germ j)) = Pi.single i 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (hzero : C.evalK e C.he = 0)
    (h : RingHom.ker (chartEvaluation C e C.he).toRingHom ≤
      Ideal.span (Set.range (parameterDiff (chartEvaluation C e C.he) C.coord)) ⊔
        (RingHom.ker (chartEvaluation C e C.he).toRingHom) ^ 2) :
    ∃ E : (Fin d → K) → schemePoints A (fieldSource K),
      ∃ l : schemePoints A (fieldSource K) → (Fin d → K),
      ContinuousAt E 0 ∧ E 0 = 0 ∧ ContinuousAt l 0 ∧ l 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : schemePoints A (fieldSource K)), E (l x) = x) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → K), l (E z) = z) ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2) := by
  obtain ⟨a, ha, ha0, _, hE0, hadd, axes, _⟩ :=
    parameter_curve_axes p C he v hv ultra t ht
  let c : Fin d → K → schemePoints A (fieldSource K) := fun i z => Additive.ofMul (a i z).1
  have hg := analyticExpSum C hC he a ha ha0 t (fun j =>
    ⟨C.coord j, fun x hx => congrFun (ht x hx) j⟩)
  have ht0 : t 0 = 0 := (congrArg (fun q : fieldSource K ⟶ A =>
    t (Additive.ofMul q)) he.symm).trans ((ht e C.he).trans hzero)
  refine ⟨expSum c, ?_⟩
  refine localFlowOfAxes (expSum c) t ?_ hE0 (parameter_continuous C he t ht)
    ht0 (parameterInjective C hC he t ht h) hadd hg axes
  let b := fun i (z : Fin d → K) => a i (z i)
  have hb : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (b i z).1 (b i z).2 f) 0 := by
    intro i f
    let πi := (ContinuousLinearMap.proj i : (Fin d → K) →L[K] K)
    have ho : AnalyticAt K (fun y => chartEvaluation C (a i y).1 (a i y).2 f)
        (πi 0) := by simpa only [map_zero] using ha i f
    exact ho.comp (πi.analyticAt 0)
  obtain ⟨u, _, hu, han⟩ := analyticFinSum C hC he Finset.univ b hb ha0
  have hcont : ContinuousAt (fun z => (Additive.ofMul (u z).1 :
      schemePoints A (fieldSource K))) 0 := by
    rw [ContinuousAt, pointAnalyticTopology, nhds_induced, tendsto_comap_iff]
    exact curveContinuous C hC u han
  have heq : (fun z => (Additive.ofMul (u z).1 : schemePoints A (fieldSource K))) =ᶠ[𝓝 0]
      expSum c := hu
  exact hcont.congr_of_eventuallyEq heq.symm

end

set_option maxHeartbeats 700000 in
theorem regularFlow (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (he : e = 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (good : (∀ i, C.evalK e C.he i = 0) ∧ Function.Bijective
      (fun D : lieSpace A e => fun i => Lie.eval A e D (C.germ i))) :
    ∃ E : (Fin d → K) → schemePoints A (fieldSource K),
      ∃ l : schemePoints A (fieldSource K) → (Fin d → K),
      ContinuousAt E 0 ∧ E 0 = 0 ∧ ContinuousAt l 0 ∧ l 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : schemePoints A (fieldSource K)), E (l x) = x) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → K), l (E z) = z) ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2) := by
  obtain ⟨V, hle, hV, hgerm, heval⟩ := affineParameters C
  have hb : Function.Bijective (fun D : lieSpace A e =>
      fun i => Lie.eval A e D (V.germ i)) := by simpa only [hgerm] using good.2
  choose v hv using fun i : Fin d => hb.2 (Pi.single i 1)
  exact affineGroupFlow p V hV he v hv ultra t
    (fun x hx => (ht x (hle hx)).trans (heval x hx).symm)
    ((heval e V.he).trans (funext good.1)) (parameterIdeal_of_lie V hV hb.1)

set_option maxHeartbeats 1100000 in
theorem groupFlow (p : ℕ) [Fact p.Prime]
    {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] {d : ℕ}
    (A : AbelianVariety K) (C : A.parameters (Fin d))
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (good : A.goodParameters C) :
    ∃ E : (Fin d → L) → A.pointsOver L, ∃ l : A.pointsOver L → (Fin d → L),
      ContinuousAt E 0 ∧ E 0 = 0 ∧ ContinuousAt l 0 ∧ l 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : A.pointsOver L), E (l x) = x) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → L), l (E z) = z) ∧
      (∀ᶠ z : (Fin d → L) × (Fin d → L) in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2) := by
  let _ := ambientBaseFinite A.variety L
  let _ := ambientBaseSeparated A.variety L
  let i := ambientAddEquiv A.variety L
  have hi : Continuous i := A.ambientAddEquiv_continuous L
  have hj : Continuous i.symm := A.ambientAddEquiv_symm_continuous L
  obtain ⟨E,l,hE,hE0,hl,hl0,he,hl',ha⟩ := regularFlow p
    (Q484.TangentBase.baseChart L C) (groupOrigin_one L A) ultra
    (groupCoord A C ∘ i.symm) (groupCoord_value L A C) (baseChart_good L C good)
  refine ⟨i.symm ∘ E, l ∘ i, hj.continuousAt.comp hE, by simp [hE0],
    ContinuousAt.comp (by rw [map_zero]; exact hl) hi.continuousAt, by simp [hl0], ?_, ?_, ?_⟩
  · have h : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hi.tendsto 0
    filter_upwards [h.eventually he] with x hx
    simpa only [Function.comp_apply, AddEquiv.symm_apply_apply] using congrArg i.symm hx
  · simpa only [Function.comp_apply, AddEquiv.apply_symm_apply] using hl'
  · filter_upwards [ha] with z hz
    simpa only [Function.comp_apply, map_add] using congrArg i.symm hz

end
end Q484.Curve

