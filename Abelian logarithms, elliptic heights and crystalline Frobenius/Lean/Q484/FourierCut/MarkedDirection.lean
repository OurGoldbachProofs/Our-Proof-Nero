import Q484.FourierCut.DirectionBudget
import Q484.Readout.CharacterJet

namespace Q484.FourierCut
open Filter Q484.Scales
variable {m D : ℕ → ℕ} {d : ℕ}
open Q484.Readout Q484.Main Matrix
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (period : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (i : Fin d) (p : Option I → I → Fin d)

noncomputable def markedDirectionRow (l : Fin d) : Letter I → ℂ :=
  let z := (Pi.single l 1 : Fin d → ℂ)
  let B := (periodMatrix period t)⁻¹
  fun a => match a with
  | .inl _ => z i
  | .inr (.inl r) => (B *ᵥ (fun s => z (p none s))) r - z i * (B *ᵥ t u) r
  | .inr (.inr (r,j)) => (B *ᵥ (fun s => z (p (some j) s))) r

set_option maxHeartbeats 1200000 in
theorem characterDirection_row
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (w : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ r, (w j r : ℂ) * y r)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (l : Fin d) :
    characterDirection H δ i p (Pi.single l 1) =
      ∑ q, markedDirectionRow period t u i p l q *
        (2 * Real.pi * Complex.I * (match q with
          | .inl _ => (a : ℂ)
          | .inr (.inl r) => (w none r : ℂ)
          | .inr (.inr (r,j)) => (w (some j) r : ℂ))) := by
  let B := (periodMatrix period t)⁻¹
  have hH (j) (z : I → ℂ) : H j z =
      2 * Real.pi * Complex.I * ∑ r, (w j r : ℂ) * (B *ᵥ z) r := by
    have h := hp j (B *ᵥ z)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (periodMatrix_unit period t),
      Matrix.one_mulVec] at h
    exact h
  have hd : δ = H none (t u) - 2 * Real.pi * Complex.I * a := by rw [hu]; ring
  simp only [characterDirection, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_unique, markedDirectionRow,
    hd, hH, B]
  simp only [mul_sub, sub_mul, neg_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib, mul_comm, mul_left_comm, mul_assoc]
  ring

theorem marked_direction_budget (h : PaperScale m D) (e : Fin d ≃ Letter I) :
    ∀ᶠ n in atTop, ∃ K : ℝ, 1 ≤ K ∧ K ≤ (m n : ℝ) ^ 1 ∧ 2 * Real.pi ≤ K ∧
      ∀ l, (∑ r, ‖markedDirectionRow period t u i p l (e r)‖) * (2 * Real.pi) ≤ K :=
  fixed_direction_budget h (fun l r => markedDirectionRow period t u i p l (e r))

end Q484.FourierCut
