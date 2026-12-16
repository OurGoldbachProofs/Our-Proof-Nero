import Q484.Smooth.GridSlice
import Q484.Smooth.Scales

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 900000 in
theorem grid_frobenius {I : Type*} [Fintype I] [DecidableEq I]
    (N s m H : ℕ) (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (A : Fin (m*s) × Bool → Matrix I I ℂ)
    (out : Matrix (sliceEndpoint H m N s) I ℂ)
    (input : Matrix I (sliceEndpoint H m N s) ℂ)
    {B δ : ℝ} {U M P : ℕ} (hRL : R * L = 1)
    (h : ∀ t j k, entryApprox B δ (A t j k)
      ((L * Matrix.diagonal (gridValue N s m H x t) * R) j k))
    (ho : ∀ j k, entryApprox B δ (out j k) ((coordOut (gridEmbed N s m H) * R) j k))
    (hi : ∀ j k, entryApprox B δ (input j k) ((L * coordIn (gridEmbed N s m H)) j k))
    (hd : Fintype.card I ≤ 2^U) (hn : m*s+1 ≤ U)
    (hb : 0 ≤ B) (hB : B ≤ 2^M) (he : δ ≤ 1 / 2^P)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2))
    (hu : 1024 ≤ U) (hm : U^400 ≤ M) (hp : M*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    Real.sqrt (∑ a, ‖slice A word out input a - exactTest N s m H a‖^2) ≤
      1 / (2 : ℝ)^(U^400) := by
  obtain ⟨ht, ht'⟩ := tail_scale hu hx hx'
  apply sliceFrob _ (slice (testStation N s m H x) word 1 1) _ (U^400)
  · rw [← grid_slice N s m H x L R hRL]
    exact slice_round_total _ _ word _ _ _ _ h ho hi hd
      (fun w => by simpa using hn) hb hB he (fullSliceHalf hc) (by omega) hm hp
  · exact testStation_error N s m H U x ht ht'
      (hc.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (by have := Nat.lt_two_pow_self (n := U); omega)

end Q484.Smooth
