import Q484.Local.AmbientInverse
import Q484.Geometry.Trivial
import Q484.Geometry.LocalNorm
import Q484.Geometry.AffineEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology sectionAlgebra

set_option maxHeartbeats 1200000 in
theorem parameter_independent {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra F L] {g : ℕ} {A : AbelianVariety F}
    (C : A.parameters (Fin g)) (good : A.goodParameters C) :
    AlgebraicIndependent F C.coord := by
  classical
  let E := A.trivialExtension
  letI : TopologicalSpace (E.ambientPoints L) := E.ambientTopology (L := L)
  obtain ⟨s,hs,h0,_,hr,_,_⟩ := ambientInverse p E C (local_norm p L).2.1
    (A.trivial_goodParameters C good)
  let W := {x : E.ambientPoints L | x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := L) C.U
  have hz : (0 : E.ambientPoints L) ∈ W := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow F L))]
    change (0 : E.points).toMul.left ((fieldSpecMap F L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap F L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum F)]
    exact C.he
  have hdom : ∀ᶠ x in 𝓝 0, s x ∈ W :=
    hs.eventually (hw.mem_nhds (h0.symm ▸ hz : s 0 ∈ W))
  obtain ⟨r,hrpos,hball⟩ := Metric.mem_nhds_iff.mp (hdom.and hr)
  intro P Q h
  apply MvPolynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  apply MvPolynomial.funext_set (fun _ => Metric.ball (0 : L) r)
    (fun _ => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hrpos))
  intro x hx
  have hb : x ∈ Metric.ball (0 : Fin g → L) r := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hrpos]
    intro i
    simpa only [Metric.mem_ball,dist_zero_right] using hx i (Set.mem_univ i)
  obtain ⟨hm,he⟩ := hball hb
  change (s x).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U at hm
  change E.ambientCoord C (s x) = x at he
  rw [VectorExtension.ambientCoord, dite_eq_left hm] at he
  let ev := ambientEval C.U (s x).toMul hm
  have hv : (fun i => ev (C.coord i)) = x := he
  change MvPolynomial.aeval C.coord P = MvPolynomial.aeval C.coord Q at h
  have hh := congrArg ev h
  rw [MvPolynomial.comp_aeval_apply C.coord ev, MvPolynomial.comp_aeval_apply C.coord ev,
    hv] at hh
  rw [MvPolynomial.eval_map,MvPolynomial.eval_map]
  exact hh

end Q484.Curve


