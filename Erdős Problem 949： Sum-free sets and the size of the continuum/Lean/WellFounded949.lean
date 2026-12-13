import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem extension_wf (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    (wf : WellFounded (L_ZFC.Mem (M := M))) :
    WellFounded (L_ZFC.Mem (M := ForcingExt ℙ hG)) := by
  have acc : ∀ a : M, ∀ τ : PName ℙ, nameRank ℙ τ.val = a →
      Acc L_ZFC.Mem (mkExt ℙ hG τ) := by
    intro a
    induction a using wf.induction with
    | h a ih =>
      rintro τ rfl
      constructor
      intro b hb
      obtain ⟨π,s,hmem,_,rfl⟩ := (memG_iff ℙ hG b τ).mp hb
      exact ih _ (nameRank_lt_of_mem ℙ τ.property hmem)
        ⟨π,(isPName_of_mem ℙ τ.property hmem).1⟩ rfl
  constructor
  intro b
  exact Quotient.inductionOn b fun τ => acc _ τ rfl

#print axioms extension_wf
end E949
