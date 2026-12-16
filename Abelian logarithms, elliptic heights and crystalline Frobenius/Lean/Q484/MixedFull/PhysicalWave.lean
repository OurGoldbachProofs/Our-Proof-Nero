import Q484.MixedFull.PhysicalColumn
import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Arch Q484.Smooth Q484.Local
variable {G F H : Type} [DecidableEq G] [CommRing F] [CommRing H] {d J : ℕ}
local notation "A₀" => (JetIndex d J × G)

theorem physical_wave (hJ : 0 < J) (A : Matrix A₀ A₀ F)
    (p : Equiv.Perm G) (σ : F →+* H) :
    (waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) (physicalize hJ A)).map σ =
      physicalize hJ ((waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) A).map σ) := by
  let B := waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) A
  have first : waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) (physicalize hJ A) =
      physicalize hJ B := by
    apply Matrix.ext
    intro i j
    have h : jetDegree (i.1.val - j.1.val) < J := by
      unfold jetDegree
      exact lt_of_le_of_lt (Finset.sum_le_sum (fun k _ => Nat.sub_le (i.1.val k)
        (j.1.val k))) i.1.property
    simp [B, physicalize, physicalRegister, shiftedJet, globalJetOrder, waveShear,
      physicalColumn, h]
  rw [first]
  apply Matrix.ext
  intro i j
  exact physicalize_pair hJ B (B.map σ) (fun a b => σ a = b) (map_zero σ)
    (fun _ _ => rfl) i j

end Q484.Mixed
