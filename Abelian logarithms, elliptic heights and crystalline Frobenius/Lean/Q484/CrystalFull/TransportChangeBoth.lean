import Q484.CrystalFull.TransportBoundary

namespace Q484.Crystal
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
variable (P : TraceCechBasis R B C T) (D : Derivation R T T)
local notation "L" => algebraMap B T
local notation "J" => algebraMap C T

theorem TraceCechBasis.transport_change_both
    (hex : ∀ t, P.transportResidue (D t) = 0)
    (a c u w : B) (b d v z : C) (f g : T)
    (hf : D f = L a - J b) (hg : D g = L c - J d)
    (hw : ∃ s : B, D (L w) = L s) (hz : ∃ r : C, D (J z) = J r) :
    P.transportResidue
      ((g + (L w - J z)) * (L a + D (L u)) - (f + (L u - J v)) * (J d + D (J z))) =
      P.transportResidue (g * L a - f * J d) := by
  obtain ⟨s,hs⟩ := hw
  obtain ⟨r,hr⟩ := hz
  have he : D (g + (L w - J z)) = L (c+s) - J (d+r) := by
    rw [map_add,map_sub,hg,hs,hr,map_add,map_add]
    abel
  have h := P.transport_boundary_first D hex (L a) f (g + (L w - J z)) (c+s) u (d+r) v he
  rw [map_add,← hr] at h
  exact h.trans (P.transport_boundary_second D hex (J d) f g a w b z hf)

end Q484.Crystal
