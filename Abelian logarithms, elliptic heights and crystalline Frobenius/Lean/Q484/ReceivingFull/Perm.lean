import Q484.Upper.BoxDiscRaw

namespace Q484.ReceivingFull
open Q484.Smooth Q484.General Q484.Criterion Q484.Readout
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {place : Ideal (𝓞 K)} [place.IsMaximal] {n N : ℕ} [NeZero N]
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)

/-- The grid automorphism in the multiplicative convention of jet_node_exclusion. -/
def discAutomorphism (v : Ideal (𝓞 F)) :
    Multiplicative (FullGrid (Fin n) N) ≃* Multiplicative (FullGrid (Fin n) N) :=
  markMulEquiv (if hv : v ∈ primesOverFinset place (𝓞 F) then b ⟨v,hv⟩ else 0)

/-- Use the same jet ordering and permutation as discCorrection. -/
def discJetPerm (l order : ℕ) (v : Ideal (𝓞 F)) :
    Equiv.Perm (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) :=
  shiftPerm (jetIndices l order) (globalJetOrder (FullGrid (Fin n) N) l order)
    (discPermutation b v)

theorem discJetPerm_apply (l order : ℕ) :
    ∀ v ∈ primesOverFinset place (𝓞 F), ∀ j g,
      discJetPerm b l order v (j,g) = (j,discAutomorphism b v g) :=
  Q484.Upper.boxDiscPermutation (d := l) b order

theorem discJetPerm_outside (l order : ℕ) (v : Ideal (𝓞 F))
    (hv : v ∉ primesOverFinset place (𝓞 F)) :
    discJetPerm b l order v = 1 := by
  apply Equiv.ext
  rintro ⟨j,g⟩
  unfold discJetPerm discPermutation
  rw [dif_neg hv]
  rfl

theorem discJetPerm_all (l order : ℕ) (v : Ideal (𝓞 F))
    (j : JetIndex l order) (g : Multiplicative (FullGrid (Fin n) N)) :
    discJetPerm b l order v (j,g) = (j,discAutomorphism b v g) := by
  by_cases hv : v ∈ primesOverFinset place (𝓞 F)
  · exact discJetPerm_apply b l order v hv j g
  rw [discJetPerm_outside b l order v hv]
  unfold discAutomorphism
  rw [dif_neg hv]
  have he : markAddEquiv (0 : Fin n → ZMod N) g.toAdd = g.toAdd := by
    rw [markAddEquiv_apply]
    simp
  exact congrArg (fun y => (j, Multiplicative.ofAdd y)) he.symm

end
end Q484.ReceivingFull
