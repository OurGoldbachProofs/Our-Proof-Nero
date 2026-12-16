import Q484.Smooth.SliceTotal
import Q484.Smooth.SliceFrob
import Q484.Smooth.TestStation

namespace Q484.Smooth
open Q484.Compression

theorem slice_restrict {I E S W : Type*} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E]
    (B : S → Matrix I I ℂ) (T : S → Matrix E E ℂ) (v : W → List S)
    (p : Matrix E I ℂ) (i : Matrix I E ℂ)
    (hpi : p * i = 1) (hi : ∀ t, B t * i = i * T t) :
    slice B v p i = slice T v 1 1 := by
  have aux (l : List S) : (l.map B).prod * i = i * (l.map T).prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]
  funext a
  unfold slice
  rw [Matrix.mul_assoc, aux, ← Matrix.mul_assoc, hpi, Matrix.mul_one]

set_option maxHeartbeats 800000 in
theorem retained_slice {I : Type*} [Fintype I] [DecidableEq I]
    (N s m H : ℕ) (x : ℝ)
    (A B : Fin (m*s) × Bool → Matrix I I ℂ)
    (out p : Matrix (sliceEndpoint H m N s) I ℂ)
    (input i : Matrix I (sliceEndpoint H m N s) ℂ)
    {R δ : ℝ} {U M P : ℕ}
    (hpi : p * i = 1) (ht : ∀ t, B t * i = i * testStation N s m H x t)
    (h : ∀ t j k, entryApprox R δ (A t j k) (B t j k))
    (ho : ∀ j k, entryApprox R δ (out j k) (p j k))
    (hi : ∀ j k, entryApprox R δ (input j k) (i j k))
    (hd : Fintype.card I ≤ 2^U) (hn : m*s+1 ≤ U)
    (hr : 0 ≤ R) (hR : R ≤ 2^M) (he : δ ≤ 1 / 2^P)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2))
    (hu : 4 ≤ U) (hm : U^400 ≤ M) (hp : M*U^3 ≤ P)
    (hx : 1024 ≤ x) (hx' : 2*((U:ℝ)^400 + 2*U + 2) ≤ x) :
    Real.sqrt (∑ a, ‖slice A word out input a - exactTest N s m H a‖^2) ≤
      1 / (2 : ℝ)^(U^400) := by
  apply sliceFrob _ (slice B word p i) _ (U^400)
  · exact slice_round_total A B word out p input i h ho hi hd
      (fun w => by simpa using hn) hr hR he (fullSliceHalf hc) hu hm hp
  · rw [slice_restrict B _ word p i hpi ht]
    exact testStation_error N s m H U x hx hx'
      (hc.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (by have := Nat.lt_two_pow_self (n := U); omega)

end Q484.Smooth

