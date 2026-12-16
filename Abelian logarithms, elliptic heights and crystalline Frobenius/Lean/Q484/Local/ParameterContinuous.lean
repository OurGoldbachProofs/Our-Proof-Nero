import Q484.Local.PointTopology
import Q484.Local.ChartBridge

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra fieldPointTopology pointAnalyticTopology

variable {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    {ρ : Type*} [Fintype ρ] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (he : e = 1)

theorem parameter_open (U : A.left.Opens) (s : Γ(A.left, U)) (V : Set K) (hV : IsOpen V) :
    IsOpen {x : schemePoints A (fieldSource K) |
      ∃ hx : pointSupport A x.toMul ∈ U, sectionValue U s x.toMul.left hx ∈ V} := by
  have hc : Continuous (fun x : schemePoints A (fieldSource K) =>
      fieldPointArrow K K ≫ x.toMul) := continuous_induced_dom
  have h := (fieldPoint_isOpen (A := A) (L := K) U s V hV).preimage hc
  convert h using 1
  ext x
  have hi : (fieldPointArrow K K ≫ x.toMul).left = x.toMul.left := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ x.toMul.left = _
    have hid : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by ext; rfl
    rw [hid, Spec.map_id, Category.id_comp]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, pointSupport, hi]

include he in
theorem parameter_domain :
    ∀ᶠ x in 𝓝 (0 : schemePoints A (fieldSource K)), pointSupport A x.toMul ∈ C.U := by
  have h : IsOpen {x : schemePoints A (fieldSource K) | pointSupport A x.toMul ∈ C.U} := by
    simpa using parameter_open (A := A) C.U 0 Set.univ isOpen_univ
  have h0 : pointSupport A 1 ∈ C.U := by rw [← he]; exact C.he
  exact h.mem_nhds (x := (0 : schemePoints A (fieldSource K))) h0

include he in
theorem parameter_section (f : Γ(A.left, C.U)) (F : schemePoints A (fieldSource K) → K)
    (h : ∀ x hx, F x = chartEvaluation C x.toMul hx f) : ContinuousAt F 0 := by
  apply tendsto_def.mpr
  intro W hw
  obtain ⟨V, hv, ho, h0⟩ := mem_nhds_iff.mp hw
  have hu : pointSupport A 1 ∈ C.U := by rw [← he]; exact C.he
  have hn := (parameter_open (A := A) C.U f V ho).mem_nhds
    (x := (0 : schemePoints A (fieldSource K))) ⟨hu, by rw [h 0 hu] at h0; exact h0⟩
  filter_upwards [hn] with x hx
  obtain ⟨hx, hh⟩ := hx
  change F x ∈ W
  rw [h x hx]
  exact hv hh

include he in
theorem parameter_continuous (t : schemePoints A (fieldSource K) → ρ → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx) : ContinuousAt t 0 := by
  apply continuousAt_pi.mpr
  intro i
  exact parameter_section C he (C.coord i) (fun x => t x i)
    (fun x hx => congrFun (ht x.toMul hx) i)

end Q484.Local


