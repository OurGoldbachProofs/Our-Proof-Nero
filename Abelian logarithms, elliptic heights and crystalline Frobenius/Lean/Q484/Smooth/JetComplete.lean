import Q484.Smooth.JetCoupling
import Q484.Smooth.JetFinite
import Q484.Smooth.JetPassive
import Q484.Smooth.JetLabel

namespace Q484.Smooth
open scoped Kronecker

set_option maxHeartbeats 2900000 in
theorem jetComplete {A B F R α : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    [Fintype R] [DecidableEq R] [Fintype α] {d J : ℕ} (T : ℕ) (hd : 0 < d)
    (M : α → Matrix A A ℂ) (w : α → R → List (Fin d))
    (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : Matrix B F ℂ) (z : F → R → Fin d → ℂ)
    (G : A → Matrix B B ℂ) (lam : A → F → ℂ)
    (h : ∀ a b f, (G a * χ) b f = lam a f * χ b f)
    (C : Matrix ((A × B) × (R → JetIndex d J)) (A × F) ℂ)
    (D : Matrix (A × F) ((A × B) × (R → JetIndex d J)) ℂ) (hcd : C * D = 1)
    (hC : ∀ y a x, C (y,a) x = ((1 : Matrix A A ℂ) ⊗ₖ χ) y x *
      tensorJetColumn J (z x.2) a) :
    let Q := fun f => jetSeries T (∑ i, (∏ r, ((w i r).map (z f r)).prod) • M i)
    let P := jetSeries T (∑ i, (M i ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ tensorJetWord ℂ J (w i))
    J * (finiteJet (R → JetIndex d J) G * P -
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => lam a f) * Q f) * D).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × B) × (R → JetIndex d J)) := by
  intro Q P
  have he := finiteJet_mul G χ lam h (fun f => tensorJetColumn J (z f)) C hC
  have hr := Nat.mul_le_mul_left J (Matrix.rank_mul_le_right
    (finiteJet (R → JetIndex d J) G) (P - C * Matrix.blockDiagonal Q * D))
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
      Matrix.mul_assoc C _ (Matrix.blockDiagonal Q), ← Matrix.blockDiagonal_mul] at hr
  exact hr.trans (jetCoupling T hd M w hw χ z C D hcd hC)

end Q484.Smooth
