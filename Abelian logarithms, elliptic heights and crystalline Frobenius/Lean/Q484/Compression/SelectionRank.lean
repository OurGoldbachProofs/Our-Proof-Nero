import Q484.Compression.RetainedRank
import Q484.Compression.SelectionCorner

noncomputable section
namespace Q484.Compression
open MvPolynomial

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem selection_conjugation (ρ : α × β → ℂ) (m J : ℕ)
    (p : MvPolynomial ↥(allSelections α β) ℂ)
    (hd : 0 < ((fullSelectionIndices α β)ᶜ).card) :
    let full := fullSelectionIndices α β
    let A := cornerDownMatrix (allSelections α β) ρ
    let B := cornerDownMatrix (allSelections α β) (-ρ)
    let C := retainedMatrix full m J (subEnd A)
    let D := retainedMatrix full m J (subEnd B)
    let M := retainedMatrix full m J (polyMul p)
    let T := retainedMatrix full m J (polyMul (aeval (linearFormSub A) p))
    C * D = 1 ∧ D * C = 1 ∧ J * (T - C * M * D).rank ≤
      (fullᶜ).card * (Fintype.card β ^ Fintype.card α * (m-1)) *
        Fintype.card (RetainedBox full m J) := by
  intro full A B C D M T
  obtain ⟨h₁,h₂,h₃⟩ := retained_conjugation full m J A B
    (selectionCorner_fixed ρ) (selectionCorner_fixed (-ρ))
    (selectionCorner_neg_mul ρ) (selectionCorner_mul_neg ρ) p hd
  refine ⟨h₁,h₂,h₃.trans_eq ?_⟩
  exact congrArg (fun n => (fullᶜ).card * (n * (m-1)) *
    Fintype.card (RetainedBox full m J)) (card_fullSelectionIndices α β)

end Q484.Compression
