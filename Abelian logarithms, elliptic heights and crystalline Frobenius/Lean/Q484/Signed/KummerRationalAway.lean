import Q484.Signed.SelmerSignedGroup
import Q484.Signed.KummerRationalPlaces
import Q484.Signed.GaloisPoint
import Q484.Signed.KummerActual

namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped Classical

local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 2000000 in
theorem kummerRationalAway (p : ℕ) [Fact p.Prime] [DecidableEq Ω]
    (Wq : WeierstrassCurve.Affine ℚ)
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (pl : RationalLocalData) (N : Subgroup G) (vp : RationalPlace) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary p E).subtype
    let away := selmerAwayGroup N vp pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype)
    (signedCoboundary N M).range ≤ away ∧
      ∀ c : G → M, QuotientAddGroup.mk c ∈ S → (fun k : N => c k) ∈ away := by
  intro E M placeInc S away
  letI := weierstrassAction Wq Ω
  letI := galoisPrimaryAction p E G
  letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
    fun v => kummerLocalAction Wq (rationalLocalAction v)
  haveI := galoisPointContinuous Wq Ω
  haveI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
  have equiv := fun v => kummerLocalEquivariant Wq (pl.res v) (rationalLocalAction v)
    (pl.emb v) (pl.comm v)
  have ht := galoisPrimary_equivariant p (Point (Wq.baseChange Ω)) G
  constructor
  · refine selmerAwayGroup_le N vp pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype) ?_
    intro v g m
    exact (congrArg (placeInc v) (ht (pl.res v g) m)).trans (equiv v g m.val)
  · intro c hc
    apply selmerAwayGroup_restrict N vp pl.res
      (fun v => (placeInc v).comp (galoisPrimary p E).subtype) c
    exact ((kummerSelmerGroup_iff pl.res placeInc (galoisPrimary p E).subtype equiv ht c).mp hc).2.2

end Q484.Signed
