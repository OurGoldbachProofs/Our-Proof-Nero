import Q484.CrystalFull.TransportChangeBoth
import Q484.Crystal.TraceTransportMatrixAction

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*} (P : TraceCechBasis R B C T)
  (Q : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
  (δ : Derivation R T T)
local notation "Z" => LinearMap.ker (kahlerTotalNext R B C T)
local notation "l" => KaehlerDifferential.map R R B T
local notation "r" => KaehlerDifferential.map R R C T
set_option maxHeartbeats 4000000

theorem transport_pull_representative (a b : R × R)
    (eq : Q.homologyMap i j (P.equiv a) = P.equiv b) :
    ∃ u : B × C, (Q.cycles i j (P.vector a)).val - (P.vector b).val =
      kahlerTotalD R B C T u := by
  have h := congrArg (curveCechForms R B C T) eq
  simp only [PrimitiveCover.homologyMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,trace_basis_forms_equiv] at h
  change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R B C T) _
      (kahlerTotalSquare R B C T)) (Q.cycles i j (P.vector a)) =
      Submodule.Quotient.mk (P.vector b) at h
  rw [Submodule.Quotient.eq] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u,congrArg Subtype.val hu.symm⟩

noncomputable def transportRawPair (x y : Z) : R :=
  P.transportResidue (y.val.2 * δ.liftKaehlerDifferential (l x.val.1.1) -
    x.val.2 * δ.liftKaehlerDifferential (r y.val.1.2))

theorem transport_closed_coeff (x : Z) :
    δ x.val.2 = δ.liftKaehlerDifferential (l x.val.1.1) -
        δ.liftKaehlerDifferential (r x.val.1.2) := by
  have e : l x.val.1.1 - r x.val.1.2 - D R T x.val.2 = 0 := x.property
  rw [← map_sub,sub_eq_zero.mp e,δ.liftKaehlerDifferential_comp_D]

theorem transport_boundary_coeff (x y : Z) (u : B × C)
    (h : x.val - y.val = kahlerTotalD R B C T u) :
    x.val.2 = y.val.2 + (algebraMap B T u.1 - algebraMap C T u.2) ∧
    δ.liftKaehlerDifferential (l x.val.1.1) =
      δ.liftKaehlerDifferential (l y.val.1.1) + δ (algebraMap B T u.1) ∧
    δ.liftKaehlerDifferential (r x.val.1.2) =
      δ.liftKaehlerDifferential (r y.val.1.2) + δ (algebraMap C T u.2) := by
  have e : x.val = y.val + ((D R B u.1,D R C u.2),algebraMap B T u.1 - algebraMap C T u.2) := by
    rw [sub_eq_iff_eq_add.mp h,add_comm]
    rfl
  rw [e]
  simp only [Prod.fst_add,Prod.snd_add,
    map_add,KaehlerDifferential.map_D,δ.liftKaehlerDifferential_comp_D,and_self]

end Q484.Crystal


