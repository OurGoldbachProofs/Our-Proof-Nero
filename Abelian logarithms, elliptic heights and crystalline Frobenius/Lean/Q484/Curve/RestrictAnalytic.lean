import Q484.Curve.AnalyticStack
import Q484.Curve.IntegralPrimitive

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

theorem restrict_analytic {F R L : Type*} [Field F] [CommRing R] [Algebra F R]
    [NontriviallyNormedField L] [Algebra F L]
    (x : L → R →ₐ[F] L) (ha : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (b : R) (hb : x 0 b ≠ 0) :
    ∃ x' : L → R →ₐ[F] L, x' =ᶠ[𝓝 0] x ∧ (∀ z, x' z b ≠ 0) ∧
      ∀ a, AnalyticAt L (fun z => x' z a) 0 := by
  classical
  let x' := fun z => if x z b = 0 then x 0 else x z
  have he : x' =ᶠ[𝓝 0] x := by
    filter_upwards [(ha b).continuousAt.tendsto.eventually (isOpen_compl_singleton.mem_nhds (show x 0 b ∈ ({0} : Set L)ᶜ from hb))] with z hz
    exact if_neg hz
  refine ⟨x', he, ?_, ?_⟩
  · intro z
    unfold x'
    split
    · exact hb
    · assumption
  · intro a
    apply (ha a).congr
    filter_upwards [he] with z hz
    exact congrArg (fun ψ : R →ₐ[F] L => ψ a) hz.symm

theorem ambientLogPrimitive_germ {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {A : AbelianVariety F} {E : VectorExtension A} {d : ℕ}
    {V : Type*} [AddCommGroup V] [Module L V]
    {C : E.parameters (Fin d)} {y y' : L → E.ambientPoints L}
    {T : (Fin d → L) →ₗ[L] V} {c : V} {f : L → V}
    (h : ambientLogPrimitive E C y T c f) (hy : y =ᶠ[𝓝 0] y') :
    ∃ f' : L → V, ambientLogPrimitive E C y' T c f' ∧ f' =ᶠ[𝓝 0] f := by
  obtain ⟨exp,w,hc,h0,ha,hd,he,hw,hw0,hi,hj,hf⟩ := h
  refine ⟨fun z => c + T (w (E.ambientCoord C (y' z - y' 0))),
    ⟨exp,w,hc,h0,ha,hd,he,hw,hw0,hi,hj,fun _ => rfl⟩,?_⟩
  filter_upwards [hy] with z hz
  rw [hf z,hz,hy.self_of_nhds]



theorem ambientLogPrimitive_congr {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {A : AbelianVariety F} {E : VectorExtension A} {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace L V]
    {C : E.parameters (Fin d)} {y y' : L → E.ambientPoints L}
    {T : (Fin d → L) →ₗ[L] V} {c : V} {f : L → V}
    (h : ambientLogPrimitive E C y T c f) (hy : y =ᶠ[𝓝 0] y') (ha : AnalyticAt L f 0) :
    ∃ f' : L → V, ambientLogPrimitive E C y' T c f' ∧ AnalyticAt L f' 0 ∧
      f' 0 = f 0 ∧ localIntegralTaylor f' = localIntegralTaylor f := by
  obtain ⟨f',h',he⟩ := ambientLogPrimitive_germ h hy
  refine ⟨f',h',ha.congr he.symm,he.self_of_nhds,?_⟩
  have hd (n : ℕ) : iteratedDeriv n f' =ᶠ[𝓝 0] iteratedDeriv n f := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      filter_upwards [ih.eventually_nhds] with z hz
      exact Filter.EventuallyEq.deriv_eq hz
  funext n
  unfold localIntegralTaylor
  rw [(hd n).self_of_nhds]

end Q484.Curve
