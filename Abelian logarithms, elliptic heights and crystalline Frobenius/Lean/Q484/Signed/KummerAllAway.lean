import Q484.Signed.CyclotomicAway
import Q484.Signed.KummerRationalAway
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
theorem kummerAllAway (p : ℕ) [Fact p.Prime] [DecidableEq Ω]
    (Wq : WeierstrassCurve.Affine ℚ)
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (pl : RationalLocalData) (N : Subgroup G) [N.Normal] (vp : RationalPlace) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary p E).subtype
    let away := cyclotomicAway N (selmerAwayGroup N vp pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype))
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
  have h := kummerRationalAway p Wq pl N vp
  refine ⟨cyclotomicAway_coboundary N _ h.1, ?_⟩
  intro c hc
  exact cyclotomicAway_restrict N _ h.1 c
    ((kummerSelmerGroup_iff pl.res placeInc (galoisPrimary p E).subtype equiv ht c).mp hc).2.1
    (h.2 c hc)

end Q484.Signed
