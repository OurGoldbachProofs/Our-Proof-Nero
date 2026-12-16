import Q484.Local.PointTopology
import Q484.Local.ParameterPair
import Q484.Local.ParameterIdeal
import Q484.Local.Overlap
import Q484.Local.PointFlow
import Q484.Local.ParameterContinuous

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra fieldPointTopology pointAnalyticTopology

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem parameterInjective {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [LocallyOfFiniteType A.hom] {d : ℕ}
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d))
    (hC : IsAffineOpen C.U) (he : e = 1)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (h : RingHom.ker (chartEvaluation C e C.he).toRingHom ≤
      Ideal.span (Set.range (parameterDiff (chartEvaluation C e C.he) C.coord)) ⊔
        (RingHom.ker (chartEvaluation C e C.he).toRingHom) ^ 2) :
    ∃ U ∈ 𝓝 (0 : schemePoints A (fieldSource K)), Set.InjOn t U := by
  classical
  let X := schemePoints A (fieldSource K)
  let E := chartEvaluation C e C.he
  let F : X → Γ(A.left, C.U) →ₐ[K] K :=
    fun x => if hx : pointSupport A x.toMul ∈ C.U then chartEvaluation C x.toMul hx else E
  have fe (x : X) (hx : pointSupport A x.toMul ∈ C.U) :
      F x = chartEvaluation C x.toMul hx := dite_eq_left hx
  have f0 : F 0 = E := by
    have h0 : (0 : X).toMul = e := he.symm
    simp only [F,h0,dite_eq_left C.he,E]
  have fc (f : Γ(A.left,C.U)) : Tendsto (fun x => F x f) (𝓝 0) (𝓝 (E f)) := by
    have hh := parameter_section C he f (fun x => F x f) (fun x hx => by rw [fe x hx])
    simpa only [ContinuousAt,f0] using hh
  obtain ⟨s, hgen⟩ := affine_chart_finiteType C hC
  let g : ↥s → Γ(A.left,C.U) := Subtype.val
  have gen : ∀ a : Γ(A.left,C.U), ∃ P : MvPolynomial (↥s) K, MvPolynomial.aeval g P = a := by
    intro a
    rw [← Set.mem_range, ← AlgHom.coe_range, ← Algebra.adjoin_eq_range, SetLike.mem_coe, hgen]
    apply Algebra.mem_top
  have hg : Algebra.adjoin K (Set.range g) = ⊤ := by
    have heq : Set.range g = (s : Set Γ(A.left,C.U)) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
    rw [heq]
    exact hgen
  let S := Localization.AtPrime (RingHom.ker E.toRingHom)
  have hloc := Ideal.map_mono (f := algebraMap Γ(A.left,C.U) S) h
  rw [Ideal.map_sup,Ideal.map_pow] at hloc
  have both := parameterPair g C.coord E hg
    (l := (𝓝 (0 : X)) ×ˢ (𝓝 (0 : X)))
    (fun z => F z.1) (fun z => F z.2)
    (fun f => (fc f).comp tendsto_fst) (fun f => (fc f).comp tendsto_snd)
    (parameterIdeal_expansion S E g C.coord gen hloc)
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp both
  have hd := parameter_domain C he
  refine ⟨(u ∩ v) ∩ {x : X | pointSupport A x.toMul ∈ C.U},
    inter_mem (inter_mem hu hv) hd, ?_⟩
  rintro x ⟨⟨hx,_⟩,hxc⟩ y ⟨⟨_,hy⟩,hyc⟩ hxy
  have ht' : C.evalK x.toMul hxc = C.evalK y.toMul hyc :=
    (ht _ hxc).symm.trans (hxy.trans (ht _ hyc))
  have hh : F x = F y := huv (show (x,y) ∈ u ×ˢ v from ⟨hx,hy⟩) (by
    intro j
    change F x (C.coord j) = F y (C.coord j)
    rw [fe x hxc,fe y hyc]
    exact congrFun ht' j)
  rw [fe x hxc,fe y hyc] at hh
  have eq := chartEvaluation_injective C hC
    (a₁ := ⟨x.toMul,hxc⟩) (a₂ := ⟨y.toMul,hyc⟩) hh
  exact congrArg (fun z => Additive.ofMul z.val) eq

end Q484.Local

