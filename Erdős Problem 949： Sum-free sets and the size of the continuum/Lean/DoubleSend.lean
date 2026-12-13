import DoubleColor
import EncColorBridge
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.Enc.Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}

theorem coarse_send (F : CompleteOrderedFieldM M) {idx : ι → M} (hi : Function.Injective idx)
    {f enum : M → M} (hf : DefFn1 M f) (he : DefFn1 M enum)
    {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)
    {mark : M → M → M} (hm : DefFn2 M mark) {u v A r s : M} {x y : ι →₀ ℚ}
    (hx : encode idx (rat F) x = u) (hy : encode idx (rat F) y = v)
    (eq : coarse hf he hr ht hm (ratSetM F) A r u = coarse hf he hr ht hm (ratSetM F) A s v)
    {P Q : Piece ι} {k : ℕ} (e : Fin k ≃ members (length (f u)))
    (a : Fin k ≃ P.coords) (b : Fin k ≃ Q.coords)
    (ha : ∀ j, (enum (f u) ⬝ₘ enumIdx e j) = idx (a j).val)
    (hb : ∀ j, (enum (f v) ⬝ₘ enumIdx e j) = idx (b j).val) :
    pull (a.symm.trans b).symm (pull Subtype.val x) = pull Subtype.val y := by
  obtain ⟨painted,other⟩ := opairM_inj eq
  have len : length (f u) = length (f v) := (opairM_inj painted).1
  have tags := (opairM_inj other).2
  rw [← len] at tags
  funext l
  obtain ⟨j,rfl⟩ := b.surjective l
  simp only [pull,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  have coeff : ∀ q : ℚ, (x (a j).val ≠ 0 ∧ q = x (a j).val) ↔
      (y (b j).val ≠ 0 ∧ q = y (b j).val) := by
    intro q
    have entry := tag_eq tags (i := enumIdx e j) (e j).property (rat_mem F q)
    rw [ha,hb] at entry
    change opairM _ _ ∈ members u ↔ opairM _ _ ∈ members v at entry
    rw [← hx,← hy,members_encode,members_encode,graph_mem_iff hi (rat_inj F),
      graph_mem_iff hi (rat_inj F)] at entry
    exact entry
  by_cases z : x (a j).val = 0
  · by_contra h
    have nz : y (b j).val ≠ 0 := fun hz => h (z.trans hz.symm)
    exact ((coeff _).mpr ⟨nz,rfl⟩).1 z
  · exact ((coeff _).mp ⟨z,rfl⟩).2

#print axioms coarse_send
end E949.Double
