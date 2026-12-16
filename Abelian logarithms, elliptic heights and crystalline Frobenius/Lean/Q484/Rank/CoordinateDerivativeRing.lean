import Q484.Rank.GermDirection
import Q484.Rank.ExpGermZero
import Q484.Rank.DerivativeRecover
import Q484.Rank.RationalDerivativeRing

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology

theorem coordinateDerivativeRing (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (hr : ∀ᶠ v in 𝓝 0, log (exp v) = v)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (hc : HasStrictFDerivAt (padicValues A p D ∘ exp)
      (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (hreg : ∀ a, ∃ f : (ρ → ℚ_[p]) → ℚ_[p],
      (↑f : Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p]) = expGerm A p exp he h0 a ∧
      DifferentiableAt ℚ_[p] f 0) :
    ∃ T : endRing A K →+* Module.End ℚ (ρ → ℚ), ∀ s : endRing A K,
      HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] T (rationalTensor _ s))) 0 := by
  choose f hrep hd using hreg
  have hz := fun a => expGerm_zero A p exp he h0 a (f a) (hrep a)
  have hval (C : A.parameters ρ) :
      (fun v i => f (C.germ i) v) =ᶠ[𝓝 0] (padicValues A p C ∘ exp) := by
    have hh : ∀ i, ∀ᶠ v in 𝓝 0, f (C.germ i) v = padicValues A p C (exp v) i :=
      fun i => Germ.coe_eq.mp ((hrep _).trans (expGerm_section A p exp he h0 C i))
    filter_upwards [eventually_all.mpr hh] with v hv'
    exact funext hv'
  apply rationalDerivativeRing p A log V hv exp hinv hr (coordinateTangent A K D hD)
  intro s
  have hg : Continuous (chosenEnd A K ℚ_[p] s) :=
    fieldPoint_map_continuous ℚ_[p] (Classical.choose s.property)
  refine derivative_recover log exp (chosenEnd A K ℚ_[p] s) (padicValues A p D) _
    hlog he h0 hg ?_ hc ?_
  · filter_upwards [hv.mem_nhds V.zero_mem] with x hx
    exact hinv x hx
  · have ht := germPullDifferential p A D hD _ f hrep hz hd
      (hc.hasFDerivAt.congr_of_eventuallyEq (hval D)) K s
    apply ht.congr_of_eventuallyEq
    exact (hval (parameterPull A K D s)).symm

end Q484.Rank
