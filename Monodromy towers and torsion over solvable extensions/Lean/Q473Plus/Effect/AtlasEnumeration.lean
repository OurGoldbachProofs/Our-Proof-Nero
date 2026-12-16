import Q473Plus.Effect.Framed
import Q473Plus.Effect.BranchCount
namespace Q473Plus.Effect.Atlas

deriving instance Encodable for Formula
deriving instance Encodable for Test

abbrev PresentationCode (R : Type) (p : ℕ) :=
  Σ n : ℕ, Σ u : ℕ, Test R (Fin n) × Test R (Fin p ⊕ Fin n ⊕ Fin u)

variable {R : Type} {p : ℕ} [Encodable R]

def decodePresentation (one : R) (i : ℕ) : PresentationCode R p :=
  (Encodable.decode i).getD ⟨0,0,.zero (.coeff one),.zero (.coeff one)⟩

theorem decodePresentation_surjective (one : R) :
    Function.Surjective (decodePresentation (p := p) one) := by
  intro c
  exact ⟨Encodable.encode c,by simp [decodePresentation]⟩

def findPresentation (one : R) (check : PresentationCode R p → Bool)
    (h : ∃ c, check c = true) : {c // check c = true} :=
  certificate (decodePresentation one) (decodePresentation_surjective one) check h

def presentationBound (one : R) (check : PresentationCode R p → Bool)
    (h : ∃ c, check c = true) (m d : ℕ) : ℕ :=
  let c := (findPresentation one check h).val
  atlasCount (c.2.2.1.atlas one) m d

end Q473Plus.Effect.Atlas

