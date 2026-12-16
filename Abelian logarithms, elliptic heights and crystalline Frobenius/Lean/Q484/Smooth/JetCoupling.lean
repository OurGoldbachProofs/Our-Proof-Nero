import Q484.Smooth.JetTop
import Q484.Smooth.JetPassive
import Q484.Smooth.JetLabel

namespace Q484.Smooth
open scoped Kronecker

set_option maxHeartbeats 2900000 in
theorem jetCoupling {A B F R α : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    [Fintype R] [DecidableEq R] [Fintype α] {d J : ℕ} (T : ℕ) (hd : 0 < d)
    (M : α → Matrix A A ℂ) (w : α → R → List (Fin d))
    (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : Matrix B F ℂ) (z : F → R → Fin d → ℂ)
    (C : Matrix ((A × B) × (R → JetIndex d J)) (A × F) ℂ)
    (D : Matrix (A × F) ((A × B) × (R → JetIndex d J)) ℂ) (hcd : C * D = 1)
    (hC : ∀ y a x, C (y,a) x = ((1 : Matrix A A ℂ) ⊗ₖ χ) y x *
      tensorJetColumn J (z x.2) a) :
    let Q := fun f => jetSeries T (∑ i, (∏ r, ((w i r).map (z f r)).prod) • M i)
    let P := jetSeries T (∑ i, (M i ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ tensorJetWord ℂ J (w i))
    J * (P - C * Matrix.blockDiagonal Q * D).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × B) × (R → JetIndex d J)) := by
  intro Q P
  refine jetTop hd (fun i => M i ⊗ₖ (1 : Matrix B B ℂ)) w C D hcd
    ((1 : Matrix A A ℂ) ⊗ₖ χ) (fun x => z x.2) hC hw (Matrix.blockDiagonal Q)
    (fun i x h => congrArg z (jetLabel_support Q i x h)) ?_
  rintro ⟨a,b⟩ ⟨x,f⟩
  rw [jetPassive]
  exact jetLabel_apply χ Q a b x f

end Q484.Smooth
