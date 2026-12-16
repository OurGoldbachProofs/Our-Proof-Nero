import Q484.CrystalFull.TransportResidue

namespace Q484.Crystal
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
variable (P : TraceCechBasis R B C T) (D : Derivation R T T)
local notation "L" => algebraMap B T
local notation "J" => algebraMap C T

theorem TraceCechBasis.transport_exact
    (left : ∀ b : B, ∃ x : B, D (L b) = L x)
    (right : ∀ c : C, ∃ y : C, D (J c) = J y)
    (closed : ∃ x : B, ∃ y : C, D P.η.val.2 = L x - J y)
    (f : T) : P.transportResidue (D f) = 0 := by
  obtain ⟨s,⟨b,c⟩,e⟩ := P.decompose f
  change f = s • P.η.val.2 + (L b - J c) at e
  obtain ⟨x,y,h⟩ := closed
  obtain ⟨i,hi⟩ := left b
  obtain ⟨j,hj⟩ := right c
  have a : P.transportResidue (L x - J y) = 0 := P.transport_residue_boundary (x,y)
  have d : P.transportResidue (L i - J j) = 0 := P.transport_residue_boundary (i,j)
  have ds : D (s • P.η.val.2) = s • D P.η.val.2 := D.toLinearMap.map_smul _ _
  rw [e,map_add,ds,map_sub,h,hi,hj,map_add,map_smul,a,d,smul_zero,add_zero]

theorem TraceCechBasis.transport_boundary_first
    (hex : ∀ t, P.transportResidue (D t) = 0)
    (x f g : T) (a u : B) (b v : C) (hg : D g = L a - J b) :
    P.transportResidue (g * (x + D (L u)) - (f + (L u - J v)) * J b) =
      P.transportResidue (g*x - f*J b) := by
  have e : g * (x + D (L u)) - (f + (L u - J v)) * J b =
      (g*x - f*J b) + D (g * L u) - (L (u*a) - J (v*b)) := by
    rw [Derivation.leibniz,hg,map_mul,map_mul,smul_eq_mul,smul_eq_mul]
    ring
  have h : P.transportResidue (L (u*a) - J (v*b)) = 0 :=
    P.transport_residue_boundary (u*a,v*b)
  rw [e,map_sub,map_add,hex,h,add_zero,sub_zero]

theorem TraceCechBasis.transport_boundary_second
    (hex : ∀ t, P.transportResidue (D t) = 0)
    (y f g : T) (a u : B) (b v : C) (hf : D f = L a - J b) :
    P.transportResidue ((g + (L u - J v)) * L a - f * (y + D (J v))) =
      P.transportResidue (g*L a - f*y) := by
  have e : (g + (L u - J v)) * L a - f * (y + D (J v)) =
      (g*L a - f*y) - D (f * J v) + (L (u*a) - J (v*b)) := by
    rw [Derivation.leibniz,hf,map_mul,map_mul,smul_eq_mul,smul_eq_mul]
    ring
  have h : P.transportResidue (L (u*a) - J (v*b)) = 0 :=
    P.transport_residue_boundary (u*a,v*b)
  rw [e,map_add,map_sub,hex,h,add_zero,sub_zero]

end Q484.Crystal

