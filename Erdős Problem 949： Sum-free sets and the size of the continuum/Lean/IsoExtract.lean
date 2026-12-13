import IsoValid
import IsoCode

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- A partial graph covering both enumerations is already the graph of an
internal additive bijection. -/
theorem extract {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (A : Presentation N X) (B : Presentation N Y)
    {Q : N → N → Prop} {i₁ i₂ κ K : N}
    (h₁ : IsBijM i₁ κ A.U) (h₂ : IsBijM i₂ κ B.U)
    (valid : Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q K)
    (cover : ∀ i, i ∈ₘ κ → (∃ x, x ∈ₘ K ∧ fstM x = (i₁ ⬝ₘ i)) ∧
      (∃ y, y ∈ₘ K ∧ sndM y = (i₂ ⬝ₘ i))) :
    IsBijM K A.U B.U ∧ ∀ x, x ∈ₘ A.U → ∀ y, y ∈ₘ A.U →
      (K ⬝ₘ A.add x y) = B.add (K ⬝ₘ x) (K ⬝ₘ y) := by
  have sub : K ⊆ₘ (A.U ×ₘ B.U) := valid.1
  have single := valid.2.2.2.2
  have hf : IsFuncM K A.U B.U := by
    refine ⟨sub,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := h₁.2 x hx
    obtain ⟨z,hz,he⟩ := (cover i hi).1
    obtain ⟨a,_,b,hb,rfl⟩ := mem_prodM.mp (sub _ hz)
    rw [fstM_opairM] at he
    subst a
    refine ⟨b,hb,hz,?_⟩
    intro c hc
    exact (opairM_inj (single _ hc _ hz (Or.inl (by rw [fstM_opairM,fstM_opairM])))).2
  refine ⟨⟨⟨hf,?_⟩,?_⟩,?_⟩
  · intro a ha b hb he
    apply (opairM_inj (single _ (opairM_appM_mem hf ha) _ (opairM_appM_mem hf hb)
      (Or.inr (by rwa [sndM_opairM,sndM_opairM])))).1
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := h₂.2 b hb
    obtain ⟨z,hz,he⟩ := (cover i hi).2
    obtain ⟨a,ha,c,_,rfl⟩ := mem_prodM.mp (sub _ hz)
    rw [sndM_opairM] at he
    exact ⟨a,ha,(appM_eq_of_mem hf hz).trans he⟩
  · intro x hx y hy
    apply appM_eq_of_mem hf
    have h := valid.2.2.1 _ (opairM_appM_mem hf hx) _ (opairM_appM_mem hf hy)
    change opairM (A.add (fstM (opairM x (K ⬝ₘ x))) (fstM (opairM y (K ⬝ₘ y))))
      (B.add (sndM (opairM x (K ⬝ₘ x))) (sndM (opairM y (K ⬝ₘ y)))) ∈ₘ K at h
    simpa only [fstM_opairM,sndM_opairM] using h

#print axioms extract
end E949.Iso
