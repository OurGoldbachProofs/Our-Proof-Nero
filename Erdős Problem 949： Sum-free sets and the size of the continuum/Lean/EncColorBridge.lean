import EncColorRoot
import EncPieceSpace
import EncVectorEnum
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
  (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
  {idx : ι → M} (hi : Function.Injective idx)
  {p q n r : M} {P Q : Piece ι} {k : ℕ}
include hi wf in
theorem read_piece (rep : RepPiece idx (rat F) p P) (car : Carried P.coords P.spectrum)
    (e : Fin k ≃ members n) {f : M} (hf : IsBijM f n (fstM p)) :
    ∃ a : Fin k ≃ P.coords, (∀ j, (f ⬝ₘ enumIdx e j) = idx (a j).val) ∧
      decode (finitePresentation F wf e (subM_refl n)) (pullSpec n f (ratSetM F) (sndM p)) =
        pull a '' (pull Subtype.val '' P.spectrum) := by
  let g := enum_bij e hf
  let h : ↥P.coords ≃ members (fstM p) := Equiv.ofBijective
    (fun i => ⟨idx i.val,(Set.ext_iff.mp rep.2.1 _).mpr ⟨_,i.property,rfl⟩⟩)
    ⟨fun _ _ v => Subtype.ext (hi (congrArg Subtype.val v)),by
      rintro ⟨m,hm⟩
      obtain ⟨i,hc,rfl⟩ := (Set.ext_iff.mp rep.2.1 _).mp hm
      exact ⟨⟨i,hc⟩,rfl⟩⟩
  let a := g.trans h.symm
  have align : ∀ j, enumIdx g j = idx (a j).val := by
    intro j
    exact congrArg Subtype.val (h.apply_symm_apply (g j)).symm
  refine ⟨a,align,?_⟩
  have hrep : RepPiece idx (rat F) (opairM (fstM p) (sndM p)) P := by
    rwa [← rep.1]
  obtain ⟨hs,hd⟩ := (repPiece_iff F wf hi rep.2.1.symm (subM_refl _) car a g align).mp hrep
  exact (pullSpec_decode F wf e g (enum_bij_apply e hf)
    (subM_refl n) (subM_refl _) hs).trans hd

variable {enum : M → M} (he : DefFn1 M enum) {R T : M → M → M → Prop}
  (hr : Def3 M R) (ht : Def3 M T)
include hi wf in
theorem aligned_piece (rep : RepPiece idx (rat F) p P) (seq : RepPiece idx (rat F) q Q)
    (car : Carried P.coords P.spectrum) (car' : Carried Q.coords Q.spectrum)
    (hp : IsBijM (enum p) (length p) (fstM p)) (hq : IsBijM (enum q) (length q) (fstM q))
    (eq : paint he hr ht (ratSetM F) r p = paint he hr ht (ratSetM F) r q) :
    ∃ k : ℕ, ∃ e : Fin k ≃ members (length p), ∃ a : Fin k ≃ P.coords, ∃ b : Fin k ≃ Q.coords,
    (∀ j, (enum p ⬝ₘ enumIdx e j) = idx (a j).val) ∧
    (∀ j, (enum q ⬝ₘ enumIdx e j) = idx (b j).val) ∧
    pull a '' (pull Subtype.val '' P.spectrum) = pull b '' (pull Subtype.val '' Q.spectrum) ∧
    (∀ i, idx (a i).val ∈ₘ r → (a i).val = (b i).val) ∧
    (∀ i j l, R (idx (a i).val) (idx (a j).val) (idx (a l).val) ↔
      R (idx (b i).val) (idx (b j).val) (idx (b l).val)) ∧
    (∀ i j l, T (idx (a i).val) (idx (a j).val) (idx (a l).val) ↔
      T (idx (b i).val) (idx (b j).val) (idx (b l).val)) := by
  have fin : IsFiniteM (fstM p) := (finite_absolute wf _).mpr (by rw [rep.2.1]; exact P.finite.image idx)
  obtain ⟨len,sp,root,hR,hT⟩ := paint_eq he hr ht fin eq
  obtain ⟨k,⟨e⟩⟩ := enum_exists wf (isFiniteM_iff_cardM_mem_omegaM.mp fin)
  rw [← len] at hq sp
  obtain ⟨a,ha,ea⟩ := read_piece F wf hi rep car e hp
  obtain ⟨b,hb,eb⟩ := read_piece F wf hi seq car' e hq
  refine ⟨k,e,a,b,ha,hb,?_,?_,?_,?_⟩
  · unfold length at sp
    rw [← ea,← eb,sp]
  · intro i h
    apply hi
    rw [← ha,← hb]
    exact (root (enumIdx e i) (e i).property (by rwa [ha])).symm
  · intro i j l
    simp only [← ha,← hb]
    exact hR _ _ _ (e i).property (e j).property (e l).property
  · intro i j l
    simp only [← ha,← hb]
    exact hT _ _ _ (e i).property (e j).property (e l).property
#print axioms aligned_piece
end E949.Enc.Colors
