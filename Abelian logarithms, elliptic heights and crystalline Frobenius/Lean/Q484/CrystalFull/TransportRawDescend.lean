import Q484.CrystalFull.TransportRepresentatives

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  (P : TraceCechBasis R B C T) (δ : Derivation R T T)
local notation "Z" => LinearMap.ker (kahlerTotalNext R B C T)
local notation "l" => KaehlerDifferential.map R R B T
local notation "r" => KaehlerDifferential.map R R C T
set_option maxHeartbeats 4000000

theorem transport_raw_descend (x y a b : Z) (u v : B × C)
    (hx : x.val - a.val = kahlerTotalD R B C T u)
    (hy : y.val - b.val = kahlerTotalD R B C T v)
    (ex : ∀ t, P.transportResidue (δ t) = 0)
    (left : ∀ m : Ω[B⁄R], ∃ c : B, δ.liftKaehlerDifferential (l m) = algebraMap B T c)
    (right : ∀ m : Ω[C⁄R], ∃ c : C, δ.liftKaehlerDifferential (r m) = algebraMap C T c) :
    transportRawPair P δ x y = transportRawPair P δ a b := by
  obtain ⟨e,f,_⟩ := transport_boundary_coeff δ x a u hx
  obtain ⟨g,_,k⟩ := transport_boundary_coeff δ y b v hy
  obtain ⟨i,hi⟩ := left a.val.1.1
  obtain ⟨j,hj⟩ := right a.val.1.2
  obtain ⟨m,hm⟩ := left b.val.1.1
  obtain ⟨n,hn⟩ := right b.val.1.2
  have ha := transport_closed_coeff δ a
  have hb := transport_closed_coeff δ b
  rw [hi,hj] at ha
  rw [hm,hn] at hb
  unfold transportRawPair
  rw [e,f,g,k,hi,hn]
  refine P.transport_change_both δ ex i m u.1 v.1 j n u.2 v.2 _ _ ha hb ?_ ?_
  · obtain ⟨s,hs⟩ := left (D R B v.1)
    rw [KaehlerDifferential.map_D,δ.liftKaehlerDifferential_comp_D] at hs
    exact ⟨s,hs⟩
  · obtain ⟨s,hs⟩ := right (D R C v.2)
    rw [KaehlerDifferential.map_D,δ.liftKaehlerDifferential_comp_D] at hs
    exact ⟨s,hs⟩

end Q484.Crystal
