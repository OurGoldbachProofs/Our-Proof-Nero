import Q484.Tensor.Station
import Q484.Tensor.SliceMatrix

namespace Q484.Tensor
open MvPolynomial

theorem slicePair {I J W Z K V : Type} [NormedField K] [Fintype I] [DecidableEq I]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (ops : Z → Matrix I I K) (poly : Z → Matrix I I (MvPolynomial V K))
    (words : W → List Z) (out : Matrix J I K) (input : Matrix I J K)
    (x : V → K) {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, localPair B δ (ops z i j) (eval x (poly z i j)))
    (ho : ∀ i j, ‖out i j‖ ≤ B) (hi : ∀ i j, ‖input i j‖ ≤ B)
    (p : W × J) (j : J) :
    localPair (B^(n+2)) (δ*B^(n+1)) (sliceMatrix ops words out input p j)
      (eval x (sliceMatrix poly words (out.map C) (input.map C) p j)) := by
  have hb := zero_le_one.trans hB
  have hlist (l : List Z) : List.Forall₂
      (fun (A : Matrix I I K) (P : Matrix I I (MvPolynomial V K)) =>
        ∀ i j, localPair B δ (A i j) (eval x (P i j))) (l.map ops) (l.map poly) := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (hop a) ih
  have hp := localPathBounds ultra ((words p.1).map poly) (input.map C)
    ((words p.1).map ops) input x hb hd (hlist _) (fun i k => by simp [localPair, hi i k, hd])
  have hl : ((words p.1).map poly).length ≤ n := by simpa using hlen p.1
  have H := stationSum ultra Finset.univ (fun i => out p.2 i)
    (fun i => (((words p.1).map ops).prod * input) i j)
    (fun i => (((words p.1).map poly).prod * (input.map C : Matrix I J (MvPolynomial V K))) i j)
    0 x (D := B^(n+1)) hb (mul_nonneg hd (pow_nonneg hb n)) (fun i _ => ho _ _)
    (by rw [norm_zero]; exact mul_nonneg hb (pow_nonneg hb _)) (fun i _ => by
      have h := hp i j
      have hpow := pow_le_pow_right₀ hB (Nat.succ_le_succ hl)
      exact ⟨h.1.trans hpow, h.2.1.trans hpow,
        h.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hl) hd)⟩)
  simp only [sliceMatrix, Matrix.of_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply, show B^(n+2) = B*B^(n+1) by ring,
    show δ*B^(n+1) = B*(δ*B^n) by ring]
  simpa only [map_zero, zero_add, Matrix.map_apply] using H

end Q484.Tensor

