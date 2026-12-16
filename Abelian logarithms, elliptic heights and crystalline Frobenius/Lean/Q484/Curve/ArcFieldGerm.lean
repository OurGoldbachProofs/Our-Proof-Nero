import Q484.Curve.ArcGermAnalytic
import Q484.Curve.ArcPrimitive
import Q484.Curve.ArcGermRoot
import Q484.Curve.ArcMinpoly
import Q484.Curve.ArcPolynomial
import Q484.Curve.ArcRationalGerm

namespace Q484.Curve
open Filter Topology
variable {F K L : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]

set_option maxHeartbeats 1600000 in
theorem arc_field_germ [Algebra.EssFiniteType F K] (e : K →ₐ[F] L)
    (hk : Algebra.trdeg F K ≤ 1) (t : K) (ht : Transcendental F t) :
    ∃ ψ : K →+* Germ (𝓝 (0 : L)) L,
      (∀ a : F, ψ (algebraMap F K a) = ↑(fun _ : L => algebraMap F L a)) ∧
      ψ t = ↑(fun z : L => e t + z) ∧ ∀ a, arcRegular ψ e.toRingHom a := by
  let E := IntermediateField.adjoin F ({t} : Set K)
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨hfin,b,hgen⟩ := arc_primitive_field hk t ht
  letI : FiniteDimensional E K := hfin
  have hb : IsIntegral E b := Algebra.IsIntegral.isIntegral b
  obtain ⟨φ,hφ,hc⟩ := arc_rational_germ e t ht
  have ha := arc_regular_rational e t φ hc hφ
  let j := e.toRingHom.comp (algebraMap E K)
  obtain ⟨h0,hd⟩ := arc_minpoly e.toRingHom b hb
  obtain ⟨g,hg,hg0,he⟩ := arcPolynomial j φ ha (minpoly E b) (e b) h0 hd
  obtain ⟨ψ,hψ,hbψ⟩ := arcGermRoot b hb hgen φ (↑g) he
  refine ⟨ψ,?_,?_,?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply F E K,hψ]
    exact hc a
  · exact (hψ ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩).trans hφ
  · apply arc_regular_adjoin ψ e.toRingHom b hgen _ ⟨g,hbψ,hg,hg0⟩
    intro a
    obtain ⟨f,hf,hfa,hf0⟩ := ha a
    exact ⟨f,(hψ a).trans hf,hfa,hf0⟩

end Q484.Curve
