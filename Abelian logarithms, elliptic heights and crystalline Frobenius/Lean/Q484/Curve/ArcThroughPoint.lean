import Q484.Curve.ArcFieldGerm
import Q484.Curve.ArcGermLift
import Q484.Curve.TranscendentalSupport

namespace Q484.Curve
open Filter Topology
variable {F R L : Type} [Field F] [CharZero F] [CommRing R] [IsDomain R]
  [Algebra F R] [Algebra.FiniteType F R]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]

set_option maxHeartbeats 1600000 in
theorem arc_through_point (x : R →ₐ[F] L) (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (x t)) :
    ∃ y : L → R →ₐ[F] L, y 0 = x ∧ (∀ a, AnalyticAt L (fun z => y z a) 0) ∧
      (fun z => y z t) =ᶠ[𝓝 0] fun z => x t + z := by
  let K := FractionRing R
  letI : Algebra.EssFiniteType R K := .of_isLocalization _ (nonZeroDivisors R)
  letI : Algebra.EssFiniteType F K := .comp F R K
  obtain ⟨e,he⟩ := affine_transcendental_embedding K x hk t ht
  have ht' : Transcendental F (algebraMap R K t) := by
    intro h
    apply ht
    rw [he]
    exact h.algHom e
  obtain ⟨ψ,hc,htψ,ha⟩ := arc_field_germ e hk (algebraMap R K t) ht'
  let φ := ψ.comp (algebraMap R K)
  have hc' (a : F) : φ (algebraMap F R a) = ↑(fun _ : L => algebraMap F L a) := by
    rw [← hc,IsScalarTower.algebraMap_apply F R K]
    rfl
  obtain ⟨y,hy⟩ := arcGermLift φ hc'
  have hh (a : R) : y 0 a = x a ∧ AnalyticAt L (fun z => y z a) 0 := by
    obtain ⟨f,hf,hfa,hf0⟩ := ha (algebraMap R K a)
    have eq : (fun z => y z a) =ᶠ[𝓝 0] f := Germ.coe_eq.mp ((hy a).trans hf)
    exact ⟨eq.self_of_nhds.trans (hf0.trans (he a).symm),hfa.congr eq.symm⟩
  refine ⟨y,AlgHom.ext (fun a => (hh a).1),fun a => (hh a).2,?_⟩
  rw [he t]
  exact Germ.coe_eq.mp ((hy t).trans htψ)

end Q484.Curve
