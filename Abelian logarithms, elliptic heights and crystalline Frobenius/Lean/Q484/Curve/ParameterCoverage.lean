import Q484.Curve.AffinePair
import Q484.Curve.TranscendentalParameter
import Q484.Geometry.TotalEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra fieldPointTopology
variable {F L : Type} [Field F] [CharZero F] [NontriviallyNormedField L]
    [Algebra F L] [CharZero L] [CompleteSpace L]

set_option maxHeartbeats 1200000 in
theorem transcendental_parameter_chart
    {X : Over (Spec (.of F))} [LocallyOfFiniteType X.hom]
    (U : X.left.Opens) (hu : IsAffineOpen U) [IsDomain Γ(X.left, U)]
    (hr : Algebra.trdeg F Γ(X.left, U) ≤ 1)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (t : Γ(X.left, U)) (ht : Transcendental F (sectionValue U t x.left hx)) :
    ∃ (y : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum L) ∈ U), y 0 = x ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (y z).left (hy z)) 0) ∧
      ((fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (y 0).left (hy 0) + z) ∧
      ∀ᶠ w in 𝓝 x, y (totalEval U x hx w t - sectionValue U t x.left hx) = w := by
  obtain ⟨y,hy,h0,ha,he⟩ := transcendental_scheme_parameter U hu hr p ultra x hx t ht
  refine ⟨y,hy,h0,ha,he,?_⟩
  subst x
  let g := totalEval U (y 0) hx
  let e := ambientEval U (y 0) hx
  let u := fun w => g w t - e t
  have hg (a) : Tendsto (fun w => g w a) (𝓝 (y 0)) (𝓝 (e a)) := by
    have h := (continuousAt_totalEval U (y 0) hx a).tendsto
    rw [totalEval_of_mem U (y 0) hx (y 0) hx] at h
    exact h
  have hu0 : Tendsto u (𝓝 (y 0)) (𝓝 0) := by
    simpa only [sub_self] using (hg t).sub (tendsto_const_nhds (x := e t))
  let b := fun w => ambientEval U (y (u w)) (hy (u w))
  have hb (a) : Tendsto (fun w => b w a) (𝓝 (y 0)) (𝓝 (e a)) :=
    (ha a).continuousAt.tendsto.comp hu0
  let _ := curve_section_finite U hu
  let _ : CharZero Γ(X.left, U) := ⟨by
    intro m n h
    have hh := congrArg e h
    rw [map_natCast,map_natCast] at hh
    exact Nat.cast_injective (R := L) hh⟩
  have hpair := affine_pair_unique g b e hg hb hr t ht
  have hdom := (fieldPoint_isOpen (A := X) (L := L) U t Set.univ isOpen_univ).mem_nhds
    (show ∃ h, sectionValue U t (y 0).left h ∈ (Set.univ : Set L) from ⟨hx,trivial⟩)
  filter_upwards [hpair,hu0.eventually he,hdom] with w hw hz hmem
  obtain ⟨hwU,_⟩ := hmem
  have hval : b w t = e t + (g w t - e t) := hz
  have hh := hw (by rw [hval]; ring)
  unfold g at hh
  rw [totalEval_of_mem U (y 0) hx w hwU] at hh
  apply Over.OverMorphism.ext
  change (y (u w)).left = w.left
  rw [← ambientEval_fromSpec U (y (u w)) (hy (u w)) hu, ← ambientEval_fromSpec U w hwU hu, hh]

end Q484.Curve
