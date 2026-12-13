import IsoCode
import CHSelect

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder Classical

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Reading a sparse graph outside its domain returns the given scalar zero. -/
noncomputable def readAt (z v i : M) : M :=
  if i ∈ₘ domM v then v ⬝ₘ i else z

theorem def_readAt (z : M) : DefFn2 M (readAt z) := by
  let h := CH.family_mem_def (defFn1_domM (M := M))
  have a := ((Def3.of_def2_01 h).and defFn2_appM).or
    ((Def3.of_def2_01 h.not).and (Def3.of_def1_2 (Def1.eq_const z)))
  apply a.iff_of_equiv
  intro v i b
  by_cases hi : i ∈ₘ domM v <;> simp [readAt,hi,eq_comm]

variable (K Q z : M) {f : M → M → M}

theorem def_slot (hf : DefFn2 M f) :
    Def2 M (fun p w => sndM w ≠ z ∧ f p (fstM w) = sndM w) := by
  have h : DefFn2 M (fun p w => f p (fstM w)) :=
    Iso.combine (Def3.of_def2_02 Def2.eq) (Def3.of_def2_12 defFn1_fstM) hf
  have nz := Def1.comp_fn defFn1_sndM (Def1.eq_const z).not
  have e := Def2.ex_of_def3 (h.and (Def3.of_def2_12 defFn1_sndM))
  exact (Def2.of_def1_right nz).and (e.iff_of_equiv fun p w => by simp [eq_comm])

/-- The graph of the nonzero values of a definable family. -/
noncomputable def sparse (hf : DefFn2 M f) (p : M) : M :=
  sepM (K ×ₘ Q) (Def1.of_def2_left p (def_slot z hf))

theorem def_sparse (hf : DefFn2 M f) : DefFn1 M (sparse K Q z hf) :=
  CH.fiber_def (K ×ₘ Q) (def_slot z hf)

theorem mem_sparse (hf : DefFn2 M f) (p w : M) :
    w ∈ₘ sparse K Q z hf p ↔
    ∃ i : M, i ∈ₘ K ∧ f p i ∈ₘ Q ∧ f p i ≠ z ∧ w = opairM i (f p i) := by
  rw [sparse,mem_sepM]
  constructor
  · rintro ⟨hw,hn,he⟩
    obtain ⟨i,hi,b,hb,rfl⟩ := mem_prodM.mp hw
    simp at hn he
    exact ⟨i,hi,he.symm ▸ hb,he.symm ▸ hn,by rw [he]⟩
  · rintro ⟨i,hi,hb,hn,rfl⟩
    exact ⟨opairM_mem_prodM.mpr ⟨hi,hb⟩,by simpa using hn,by simp⟩

theorem def_paired {g : M → M} (hg : DefFn1 M g) :
    DefFn2 M (fun x y => g (opairM x y)) :=
  Iso.combine (h := fun a _ => g a) defFn2_opairM defFn2_opairM (Def3.of_def2_02 hg)

theorem def_addSlot (hf : DefFn2 M f) :
    DefFn2 M (fun p i => f (readAt z (fstM p) i) (readAt z (sndM p) i)) :=
  Iso.combine
    (Iso.combine (Def3.of_def2_02 defFn1_fstM) (Def3.of_def2_12 Def2.eq) (def_readAt z))
    (Iso.combine (Def3.of_def2_02 defFn1_sndM) (Def3.of_def2_12 Def2.eq) (def_readAt z)) hf

theorem def_scaleSlot (hf : DefFn2 M f) :
    DefFn2 M (fun p i => f (fstM p) (readAt z (sndM p) i)) :=
  Iso.combine (Def3.of_def2_02 defFn1_fstM)
    (Iso.combine (Def3.of_def2_02 defFn1_sndM) (Def3.of_def2_12 Def2.eq) (def_readAt z)) hf

noncomputable def vectorAdd (hf : DefFn2 M f) (v w : M) :=
  sparse K Q z (def_addSlot z hf) (opairM v w)

noncomputable def vectorScale (hf : DefFn2 M f) (a v : M) :=
  sparse K Q z (def_scaleSlot z hf) (opairM a v)

theorem def_vectorAdd (hf : DefFn2 M f) : DefFn2 M (vectorAdd K Q z hf) :=
  def_paired (def_sparse K Q z (def_addSlot z hf))

theorem def_vectorScale (hf : DefFn2 M f) : DefFn2 M (vectorScale K Q z hf) :=
  def_paired (def_sparse K Q z (def_scaleSlot z hf))

#print axioms def_vectorAdd
#print axioms def_vectorScale
end E949.Enc
