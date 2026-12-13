import PrepMasterLimitSpec
import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem forbid_exists {κ F b q : M} (wf : WellFounded (L_ZFC.Mem (M := M)))
    (s : LimitSpec κ F b) (vq : Valid κ q) (ext : Stronger q b) :
    ∃ z : M, IsFiniteM z ∧ (∀ a, a ∈ₘ z → a ∈ₘ nodeCode b ∧ a ≠ topCode b) ∧
      ∀ y, y ∈ₘ sideCode q → sndM y ∈ₘ sndM (topCode b) →
        ∃ a, a ∈ₘ z ∧ (fstM (topCode b) ∩ₘ fstM y) ⊆ₘ fstM a := by
  classical
  let Y := {y : M | y ∈ₘ sideCode q ∧ sndM y ∈ₘ sndM (topCode b)}
  have fin : Y.Finite :=
    ((finite_absolute wf _).mp vq.2.1.2.2.2.2.2.2.2).subset (fun _ h => h.1)
  have cover : ∀ y : M, ∃ a : M, y ∈ Y → a ∈ₘ nodeCode b ∧ a ≠ topCode b ∧
      (fstM (topCode b) ∩ₘ fstM y) ⊆ₘ fstM a := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨a,ha,hsub,hne,hcov⟩ :=
        ((vq.2.2.1 _ (ext.1 _ s.valid.2.1.1)).2 y (vq.2.1.2.2.2.1 _ hy.1)).2 hy.2
      refine ⟨a,fun _ => ⟨ext.2.2.2.2.2 _ ha hsub,?_,hcov⟩⟩
      intro eq
      exact hne (eq.symm ▸ subM_refl _)
    · exact ⟨y,fun h => (hy h).elim⟩
  choose f hf using cover
  obtain ⟨z,hz,hmem⟩ := finite_realize (fin.image f)
  refine ⟨z,hz,?_,?_⟩
  · intro a ha
    change a ∈ members z at ha
    rw [hmem] at ha
    obtain ⟨y,hy,rfl⟩ := ha
    exact ⟨(hf y hy).1,(hf y hy).2.1⟩
  · intro y hy hr
    refine ⟨f y,?_,(hf y ⟨hy,hr⟩).2.2⟩
    change f y ∈ members z
    rw [hmem]
    exact ⟨y,⟨hy,hr⟩,rfl⟩
#print axioms forbid_exists
end E949.Prep.Code
