import DoubleColor
import EncColorBridge

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction E949.Enc E949.Enc.Colors
open scoped FirstOrder
namespace E949.Double
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {idx : ι → M} {P Q : Piece ι} {k : ℕ}
    {f enum : M → M} (hf : DefFn1 M f) (he : DefFn1 M enum)
    {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)
    {mark : M → M → M} (hm : DefFn2 M mark)
    {D A r s x y : M}

/-- Reading the root and marked point at matching enumeration positions. -/
theorem aligned_positions (fin : IsFiniteM (fstM (f x)))
    (eq : coarse hf he hr ht hm D A r x = coarse hf he hr ht hm D A s y)
    (e : Fin k ≃ members (length (f x))) (a : Fin k ≃ P.coords) (b : Fin k ≃ Q.coords)
    (ha : ∀ j, (enum (f x) ⬝ₘ enumIdx e j) = idx (a j).val)
    (hb : ∀ j, (enum (f y) ⬝ₘ enumIdx e j) = idx (b j).val) :
    ∀ i, (idx (a i).val ∈ₘ r ↔ idx (b i).val ∈ₘ s) ∧
      (idx (a i).val = mark r x ↔ idx (b i).val = mark s y) := by
  obtain ⟨hp,rest⟩ := opairM_inj eq
  have len := (paint_eq he hr ht fin hp).1
  have pos := (opairM_inj rest).1
  intro i
  rw [← ha i,← hb i]
  exact positions_eq (hf.comp length_fn) (hf.comp he) hm (x := x) (y := y)
    (r := r) (s := s) (isFiniteM_iff_cardM_mem_omegaM.mp fin) len pos
    (enumIdx e i) (e i).property

/-- The coordinate equivalence carries the moving root and the marked point. -/
theorem mirror_positions (fin : IsFiniteM (fstM (f x)))
    (eq : coarse hf he hr ht hm D A r x = coarse hf he hr ht hm D A s y)
    (e : Fin k ≃ members (length (f x))) (a : Fin k ≃ P.coords) (b : Fin k ≃ Q.coords)
    (ha : ∀ j, (enum (f x) ⬝ₘ enumIdx e j) = idx (a j).val)
    (hb : ∀ j, (enum (f y) ⬝ₘ enumIdx e j) = idx (b j).val) :
    ∀ u : P.coords, (idx u.val ∈ₘ r ↔ idx ((a.symm.trans b) u).val ∈ₘ s) ∧
      (idx u.val = mark r x ↔ idx ((a.symm.trans b) u).val = mark s y) := by
  intro u
  simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using
    aligned_positions hf he hr ht hm fin eq e a b ha hb (a.symm u)

#print axioms aligned_positions
#print axioms mirror_positions
end E949.Double
