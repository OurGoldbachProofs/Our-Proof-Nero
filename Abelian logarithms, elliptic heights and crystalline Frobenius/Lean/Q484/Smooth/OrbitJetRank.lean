import Q484.Smooth.JetComplete
import Q484.Smooth.JetDescent
import Q484.Smooth.JetFinite
import Q484.Smooth.JetPassive
import Q484.Smooth.JetLabel

namespace Q484.Smooth
open scoped Kronecker

set_option maxHeartbeats 2900000 in
theorem orbitJetRank {A B F R α K : Type*} [Field K] [CharZero K] (τ : K →+* ℂ) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    [Fintype R] [DecidableEq R] [Fintype α] {d J : ℕ} (T : ℕ) (hd : 0 < d)
    (M : α → Matrix A A K) (w : α → R → List (Fin d))
    (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : Matrix B F ℂ) (z : F → R → Fin d → ℂ)
    (G : A → Matrix B B K) (lam : A → F → ℂ)
    (h : ∀ a b f, ((G a).map τ * χ) b f = lam a f * χ b f)
    (C : Matrix ((A × B) × (R → JetIndex d J)) (A × F) ℂ)
    (D : Matrix (A × F) ((A × B) × (R → JetIndex d J)) ℂ) (hcd : C * D = 1)
    (hC : ∀ y a x, C (y,a) x = ((1 : Matrix A A ℂ) ⊗ₖ χ) y x *
      tensorJetColumn J (z x.2) a) :
    let Q := fun f => jetSeries T (∑ i, (∏ r, ((w i r).map (z f r)).prod) • (M i).map τ)
    let Z := finiteJetK (R → JetIndex d J) G *
      jetSeriesK T (∑ i, (M i ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i))
    J * (Z.map τ -
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => lam a f) * Q f) * D).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × B) × (R → JetIndex d J)) := by
  intro Q Z
  unfold Z
  rw [jetDescent τ J T M G w]
  exact jetComplete T hd (fun i => (M i).map τ) w hw χ z (fun a => (G a).map τ) lam h C D hcd hC

end Q484.Smooth
