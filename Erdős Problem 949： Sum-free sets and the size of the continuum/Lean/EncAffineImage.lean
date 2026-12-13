import EncAffine
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def affineImageM (f S : M) : M := imageM S (DefFn2.fix_left defFn2_appM f)

noncomputable def affinePreimageM (VW S : M) : M :=
  sepM (fstM VW) (Def1.comp_fn (DefFn2.fix_left defFn2_appM (sndM VW)) (Def1.mem_const S))

theorem def_affineImageM : DefFn2 M (affineImageM (M := M)) := by
  have d : Definable M (fun a : Fin 5 → M => a 4 ∈ₘ a 1 ∧ (a 0 ⬝ₘ a 4) = a 3) :=
    (Definable.mem 4 1).and
      (Definable.reindex (g := (![0,4,3] : Fin 3 → Fin 5)) defFn2_appM)
  exact (Definable.all ((Definable.ex d).iff (Definable.mem 3 2))).iff_of_equiv fun a => by
    change (∀ y : M, (∃ x : M, x ∈ₘ a 1 ∧ (a 0 ⬝ₘ x) = y) ↔ y ∈ₘ a 2) ↔
      affineImageM (a 0) (a 1) = a 2
    constructor
    · intro h
      exact extM fun y => (mem_imageM (DefFn2.fix_left defFn2_appM (a 0))).trans (h y)
    · intro h y
      rw [← h,affineImageM,mem_imageM]

theorem def_affinePreimageM : DefFn2 M (affinePreimageM (M := M)) := by
  have d : Def3 M (fun v s x => x ∈ₘ fstM v ∧ (sndM v ⬝ₘ x) ∈ₘ s) := by
    apply curry₃
    have v : DefFn1 M (fun t => fstM (fstM t)) := defFn1_fstM.comp defFn1_fstM
    exact (comp₂ Def2.mem defFn1_sndM (v.comp defFn1_fstM)).and
      (comp₂ Def2.mem (DefFn1.comp2 (v.comp defFn1_sndM) defFn1_sndM defFn2_appM)
        (defFn1_fstM.comp defFn1_sndM))
  have d4 : Definable M (fun a : Fin 4 → M =>
      a 3 ∈ₘ fstM (a 0) ∧ (sndM (a 0) ⬝ₘ a 3) ∈ₘ a 1) :=
    Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) d
  exact (Definable.all (d4.iff (Definable.mem 3 2))).iff_of_equiv fun a => by
    change (∀ y : M, (y ∈ₘ fstM (a 0) ∧ (sndM (a 0) ⬝ₘ y) ∈ₘ a 1) ↔ y ∈ₘ a 2) ↔
      affinePreimageM (a 0) (a 1) = a 2
    constructor
    · intro h
      apply extM
      intro y
      rw [affinePreimageM,mem_sepM]
      exact h y
    · intro h y
      rw [← h,affinePreimageM,mem_sepM]

theorem def_MidMapM {addA addB : M → M → M} (hA : DefFn2 M addA) (hB : DefFn2 M addB) :
    Def3 M (fun U V f => MidMapM U V addA addB f) := by
  have goal : Def3 M (fun U V f => IsFuncM f U V) :=
    Definable.reindex (g := (![2,0,1] : Fin 3 → Fin 3)) def3_isFuncM
  apply goal.and
  apply curry₃
  apply all_def
  apply Def1.imp
  · exact comp₂ Def2.mem defFn1_sndM
      (((defFn1_fstM.comp defFn1_fstM).comp defFn1_fstM))
  apply all_def
  apply Def1.imp
  · exact comp₂ Def2.mem defFn1_sndM
      ((((defFn1_fstM.comp defFn1_fstM).comp defFn1_fstM).comp defFn1_fstM))
  apply all_def
  apply Def1.imp
  · exact comp₂ Def2.mem defFn1_sndM
      (((((defFn1_fstM.comp defFn1_fstM).comp defFn1_fstM).comp defFn1_fstM).comp defFn1_fstM))
  have x : DefFn1 M (fun t => sndM (fstM (fstM t))) :=
    (defFn1_fstM.comp defFn1_fstM).comp defFn1_sndM
  have y : DefFn1 M (fun t => sndM (fstM t)) := defFn1_fstM.comp defFn1_sndM
  have z : DefFn1 M (fun t => sndM t) := defFn1_sndM
  have f : DefFn1 M (fun t => sndM (fstM (fstM (fstM t)))) := defFn1_fstM.comp x
  exact ((DefFn1.comp2 x y hA).eq_fn (DefFn1.comp2 z z hA)).imp
    ((DefFn1.comp2 (DefFn1.comp2 f x defFn2_appM) (DefFn1.comp2 f y defFn2_appM) hB).eq_fn
      (DefFn1.comp2 (DefFn1.comp2 f z defFn2_appM) (DefFn1.comp2 f z defFn2_appM) hB))

def decode {X : Type*} [AddCommGroup X] (A : Presentation M X) (S : M) : Set X :=
  {x | A.e x ∈ₘ S}

variable {n m : ℕ} (A : Presentation M (Space n)) (B : Presentation M (Space m))
    {f S : M} {a : Aff n m}

theorem decode_image (hf : ∀ x, (f ⬝ₘ A.e x) = B.e (affine a x))
    (hs : S ⊆ₘ A.U) :
    decode B (affineImageM f S) = affine a '' decode A S := by
  ext y
  change B.e y ∈ₘ affineImageM f S ↔ _
  rw [affineImageM,mem_imageM]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨x,rfl⟩ := (A.rep v).mp (hs v hv)
    exact ⟨x,hv,B.inj ((hf x).symm.trans he)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A.e x,hx,hf x⟩

theorem decode_preimage (hf : ∀ x, (f ⬝ₘ A.e x) = B.e (affine a x)) (S : M) :
    decode A (affinePreimageM (opairM A.U f) S) = affine a ⁻¹' decode B S := by
  ext x
  change A.e x ∈ₘ affinePreimageM (opairM A.U f) S ↔ B.e (affine a x) ∈ₘ S
  rw [affinePreimageM,mem_sepM]
  simp only [fstM_opairM,sndM_opairM,hf,A.mem,true_and]

theorem affineImageM_sub (h : IsFuncM f A.U B.U) (hs : S ⊆ₘ A.U) :
    affineImageM f S ⊆ₘ B.U := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (mem_imageM _).mp hz
  exact appM_mem h (hs x hx)

theorem affinePreimageM_sub (V f S : M) :
    affinePreimageM (opairM V f) S ⊆ₘ V := by
  intro x hx
  have hm := (mem_sepM _).mp hx
  simpa only [fstM_opairM] using hm.1

#print axioms def_MidMapM
#print axioms decode_image
#print axioms decode_preimage
end E949.Enc
