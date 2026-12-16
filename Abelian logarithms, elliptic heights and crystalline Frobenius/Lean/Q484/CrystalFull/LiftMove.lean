import Q484.CrystalFull.LiftChangePlace
import Q484.CrystalFull.LiftAcrossLinear
import Q484.CrystalFull.LiftSingleGraph
import Q484.CrystalFull.LiftRationalDefinition

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

set_option maxHeartbeats 2600000 in
theorem MarkedReduction.changePlace {K k : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [Infinite K] [Field k]
    {B B' : ValuationSubring K} [DecidableEq (ResidueField B)] [DecidableEq (ResidueField B')]
    {V : WeierstrassCurve k} {T : Bool × Bool → MvPolynomial Bool k}
    (m : MarkedReduction B V T)
    (g : B ≃+* B') (σ : K ≃+* K) (ρ : ResidueField B ≃+* ResidueField B')
    (gK : B'.toSubring.subtype.comp g.toRingHom = σ.toRingHom.comp B.toSubring.subtype)
    (gk : (residue B').comp g.toRingHom = ρ.toRingHom.comp (residue B)) :
    Nonempty (MarkedReduction B' V T) := by
  letI := m.goodGeneric
  letI := m.goodSpecial
  letI := m.goodTarget
  letI := m.good
  letI : (m.generic.map σ.toRingHom).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact m.generic.isUnit_Δ.map _⟩
  letI : (m.special.map ρ.toRingHom).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact m.special.isUnit_Δ.map _⟩
  letI : (m.target.map ρ.toRingHom).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact m.target.isUnit_Δ.map _⟩
  obtain ⟨U,hU⟩ := m.generic_graph
  obtain ⟨a,ha,ca⟩ := represents_conjugate_strong σ m.generic U m.lift hU
  obtain ⟨b,hb,cb⟩ := represents_conjugate_strong ρ m.target _ m.action m.graph
  let i := point_conjugacy σ m.generic
  let j := point_conjugacy ρ m.special
  let f := point_conjugacy ρ m.target
  refine ⟨{
    embedding := ρ.toRingHom.comp m.embedding
    target := m.target.map ρ.toRingHom
    goodTarget := inferInstance
    equation := by rw [← WeierstrassCurve.map_map,m.equation]
    action := b
    graph := ?_
    model := m.model.map g.toRingHom
    good := ⟨by rw [WeierstrassCurve.map_Δ]; exact m.model.isUnit_Δ.map _⟩
    generic := m.generic.map σ.toRingHom
    special := m.special.map ρ.toRingHom
    goodGeneric := inferInstance
    goodSpecial := inferInstance
    he := by rw [WeierstrassCurve.map_map,gK,← WeierstrassCurve.map_map,m.he]
    hd := by rw [WeierstrassCurve.map_map,gk,← WeierstrassCurve.map_map,m.hd]
    marking := j.symm.trans (m.marking.trans f)
    linear := linear_marking_across_places ρ j f (point_conjugacy_coords ρ m.special)
      (point_conjugacy_coords ρ m.target) m.marking m.linear
    lift := a
    rational := rational_of_graph _ _ _ ha
    reduction := j ∘ m.reduction ∘ i.symm
    residueRule := change_place_point_reduction (R := ↥B) (R' := ↥B')
      B.toSubring.subtype B'.toSubring.subtype (residue B) (residue B') g σ ρ
      (fun x => DFunLike.congr_fun gK x) (fun x => DFunLike.congr_fun gk x)
      m.generic m.special m.reduction m.residueRule
    commutes := ?_ }⟩
  · simpa only [Function.comp_def,MvPolynomial.map_map] using hb
  · intro y
    obtain ⟨x,rfl⟩ := i.surjective y
    have c : a (i x) = i (m.lift x) := ca x
    simp only [c,AddEquiv.trans_apply,Function.comp_apply,i.symm_apply_apply,
      j.symm_apply_apply,m.commutes]
    exact (cb _).symm

end Q484.CrystalFull
