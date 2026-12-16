import Q484.Stopping.NodeSpectator

import Q484.Scales.CoordinateSize

namespace Q484.Stopping
open Q484.Smooth Q484.Scales
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem node_jet_card {k B m d J c g : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (hk : 2 ≤ k) (hm : 0 < m) (hJ : J ≤ m^2)
    (hc : k*(g+1)^k + (2*d)*k + k*k*g ≤ c)
    (hp : Fintype.card P ≤ (g+1)^k*((1+B)^k-B^k))
    [NeZero (m^k)] {W₂ W₃ : Type} [Fintype W₂] [Fintype W₃]
    (h₃ : Fintype.card W₃ = Fintype.card ((P → ZMod (m^k)) × (Fin k × Fin B → JetIndex d J)))
    (hcard : Fintype.card W₃ * (m^k)^(k*(B*g)) = Fintype.card W₂ * (m^k)^k) :
    Fintype.card W₂ ≤ m^(c*((1+B)^k-B^k)) := by
  simp only [h₃, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  refine node_spectator (B:=B) (D:=g) (C:=2*d) (A:=(g+1)^k)
    (P:=Fintype.card P) (W:=Fintype.card (JetIndex d J)^(k*B))
    (W₂:=Fintype.card W₂) hk hm hc hp ?_ hcard
  rw [pow_mul m (2*d), pow_mul m 2]
  exact Nat.pow_le_pow_left ((coordinate_jet_bound d J).trans (Nat.pow_le_pow_left hJ _)) _

end Q484.Stopping
