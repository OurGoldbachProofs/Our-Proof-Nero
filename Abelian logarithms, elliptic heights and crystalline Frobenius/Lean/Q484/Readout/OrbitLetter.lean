import Q484.Readout.ShiftConjugate
import Q484.Readout.SeriesUnique

namespace Q484.Readout
open Q484.Arch

variable {F X Y : Type} [Field F] [DecidableEq X] [Fintype Y] {d : ℕ}

theorem orbitLetter (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S)
    (Φ p : Equiv.Perm X) (a : X → (Fin d → ℕ) → F)
    (b : X → (Fin d → ℕ) → ℂ) (τ ψ : F →+* ℂ)
    (he : ∀ x k, ψ (a x k) = τ (a (Φ x) k))
    {r : ℕ} {δ : ℝ} (L E : Matrix Y Y ℂ)
    (h : (shiftedJet S e p a).map τ = shiftedJet S e p b + L + E)
    (hl : L.rank ≤ r) (hε : ∀ i j, ‖E i j‖ ≤ δ) :
    ∃ L' E' : Matrix Y Y ℂ, (shiftedJet S e p a).map ψ =
      shiftedJet S e p (fun x => b (Φ x)) + L' + E' ∧
      L'.rank ≤ r ∧ ∀ i j, ‖E' i j‖ ≤ δ := by
  let u := shiftPerm S e (p.symm.trans (Φ.trans p))
  let v := shiftPerm S e Φ
  refine ⟨L.submatrix u v, E.submatrix u v, ?_,
    (Matrix.rank_submatrix_le _ _ _).trans hl, fun i j => hε (u i) (v j)⟩
  have hmap : (shiftedJet S e p a).map ψ = (shiftedJet S e p (fun x => a (Φ x))).map τ := by
    ext i j
    simp only [shiftedJet, Matrix.map_apply, Matrix.of_apply]
    split <;> simp [he]
  rw [hmap, shiftedJet_fixed, shiftedJet_fixed]
  change ((shiftedJet S e p a).map τ).submatrix u v = _
  rw [h]
  rfl

theorem orbitJet_coeff (Φ : Equiv.Perm X) (a : X → (Fin d → ℕ) → F)
    (τ ψ : F →+* ℂ) {r : ℝ} (hr : 0 < r)
    (f : X → (Fin d → ℂ) → ℂ)
    (hτ : ∀ x v, (∀ i, ‖v i‖ = 1) → HasSum
      (fun k => τ (a x k) * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f x v))
    (hψ : ∀ x v, (∀ i, ‖v i‖ = 1) → HasSum
      (fun k => ψ (a x k) * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i) (f (Φ x) v)) :
    ∀ x k, ψ (a x k) = τ (a (Φ x) k) :=
  fun x => series_unique hr (fun k => ψ (a x k)) (fun k => τ (a (Φ x) k))
    (f (Φ x)) (hψ x) (hτ (Φ x))

end Q484.Readout
