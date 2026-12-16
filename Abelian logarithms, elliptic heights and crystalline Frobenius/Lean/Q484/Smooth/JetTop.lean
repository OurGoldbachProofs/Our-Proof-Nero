import Q484.Smooth.JetPower
import Q484.Smooth.LayerRank

namespace Q484.Smooth
open scoped Kronecker

set_option maxHeartbeats 2400000 in
theorem jetTop {R Y X α : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    [Fintype α] [Fintype X] {d J T : ℕ} (hd : 0 < d)
    (M : α → Matrix Y Y ℂ) (w : α → R → List (Fin d))
    (C : Matrix (Y × (R → JetIndex d J)) X ℂ)
    (D : Matrix X (Y × (R → JetIndex d J)) ℂ) (hcd : C * D = 1)
    (c : Matrix Y X ℂ) (z : X → R → Fin d → ℂ)
    (hC : ∀ y a x, C (y,a) x = c y x * tensorJetColumn J (z x) a)
    (hw : ∀ i r, (w i r).length ≤ 1)
    (Q : Matrix X X ℂ) (hz : ∀ i x, Q i x ≠ 0 → z i = z x)
    (hQ : ∀ y x, (c * Q) y x =
      (jetSeries T (∑ i, (∏ r, ((w i r).map (z x r)).prod) • M i) * c) y x) :
    J * (jetSeries T (∑ i, M i ⊗ₖ tensorJetWord ℂ J (w i)) - C * Q * D).rank ≤
      Fintype.card R * d * T * Fintype.card (Y × (R → JetIndex d J)) := by
  let B := jetSeries T (∑ i, M i ⊗ₖ tensorJetWord ℂ J (w i))
  have h : J * (B * C - C * Q).rank ≤
      Fintype.card R * d * T * Fintype.card (Y × (R → JetIndex d J)) := by
    refine layerRank (T := T) (Equiv.refl _) _ hd ?_
    rintro ⟨y,a⟩ ha x
    rw [Matrix.sub_apply, sub_eq_zero]
    unfold B
    rw [jetSeries_apply M w C c z hC hw y a x ha, ← hQ, Matrix.mul_apply,
      Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Q i x = 0
    · simp [hi]
    · rw [hC, hz i x hi]
      ring
  have hh := Nat.mul_le_mul_left J (Matrix.rank_mul_le_left (B * C - C * Q) D)
  rw [Matrix.sub_mul, Matrix.mul_assoc B C D, hcd, Matrix.mul_one] at hh
  exact hh.trans h

end Q484.Smooth
