import Q484.Signed.CMMarkTaylorBoth
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
open Filter

variable {F K : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K]
    (σ : F →+* K) (d : ℕ → F) (y : F) (z : K)
    {A B R : ℝ}

theorem cm_mark_taylor_matrix (L : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n) (hy : ‖σ y‖ * B * (p : ℝ) * R ≤ 1)
    (hz : ‖z‖ ≤ R / 2) {m : ℕ} (axis : Fin m) (S : Finset (Fin m → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S) :
    let a := fun t : Fin m → ℕ => if ∀ j, j ≠ axis → t j = 0 then
      ∑' h : ℕ, σ (cmMarkTaylorCoeff d y (∑ i, t i) h) * z^h else 0
    let b := fun t : Fin m → ℕ => if ∀ j, j ≠ axis → t j = 0 then
      ∑ h : Fin (L+1), σ (cmMarkTaylorCoeff d y (∑ i, t i) h.val) * z^h.val else 0
    CMJetError (fun r : ↥S => ∑ i, r.val i) A (B * (p : ℝ)) ((1/2 : ℝ)^(L+1))
      (cmJetMatrix S a) (cmJetMatrix S b) := by
  intro a b
  have aux (t : Fin m → ℕ) :
      ‖a t‖ ≤ A * (B * (p : ℝ))^(∑ i, t i) ∧
      ‖b t‖ ≤ A * (B * (p : ℝ))^(∑ i, t i) ∧
      ‖a t - b t‖ ≤ A * (B * (p : ℝ))^(∑ i, t i) * (1/2 : ℝ)^(L+1) := by
    by_cases hu : ∀ j, j ≠ axis → t j = 0
    · simp only [a, b, if_pos hu]
      exact cm_mark_taylor_both p σ d y z (∑ i, t i) L hA hB hR hd hy hz
    · simp only [a, b, if_neg hu, sub_zero, norm_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  exact cm_mark_jet_error S hS a b hA (by positivity) (by positivity)
    (fun t _ => (aux t).1) (fun t _ => (aux t).2.1) (fun t _ => (aux t).2.2)

end Q484.Signed
