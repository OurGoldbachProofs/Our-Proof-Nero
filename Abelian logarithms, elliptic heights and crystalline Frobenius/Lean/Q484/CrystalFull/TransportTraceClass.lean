import Q484.CrystalFull.TransportResidue

namespace Q484.Crystal
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

theorem TraceCechBasis.transport_trace_class (P : TraceCechBasis R B C T)
    (F : T →ₗ[R] R)
    (boundary : ∀ b c, F (algebraMap B T b - algebraMap C T c) = 0) (t : T) :
    F t = P.transportResidue t * F P.η.val.2 := by
  obtain ⟨s,⟨b,c⟩,e⟩ := P.decompose t
  change t = s • P.η.val.2 + (algebraMap B T b - algebraMap C T c) at e
  have h : P.transportResidue (algebraMap B T b - algebraMap C T c) = 0 :=
    P.transport_residue_boundary (b,c)
  rw [e,map_add,map_smul,boundary,add_zero,map_add,map_smul,P.transport_residue_eta,
    h,add_zero,smul_eq_mul,smul_eq_mul,mul_one]

theorem TraceCechBasis.transport_trace_degree (P : TraceCechBasis R B C T)
    (F : T →ₗ[R] R)
    (boundary : ∀ b c, F (algebraMap B T b - algebraMap C T c) = 0)
    (dlog : T) (ord : P.transportResidue dlog = -3) (q : R)
    (deg : F dlog = -3 * q) :
    -3 * F P.η.val.2 = -3 * q := by
  rw [P.transport_trace_class F boundary dlog,ord] at deg
  exact deg

end Q484.Crystal
