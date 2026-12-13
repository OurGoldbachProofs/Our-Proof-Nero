import DoubleColor
import EncColorBridge
import HistoryMirror

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.External E949.Restriction E949.Enc E949.Enc.Colors
open scoped FirstOrder
namespace E949.Double
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
  {ι α : Type} [LinearOrder α] [OrderBot α]
  {idx : ι → M} {ord : α → M} {K : Data ι α}
  {P Q : Piece ι} {k : ℕ}
  {f enum : M → M} (hf : DefFn1 M f) (he : DefFn1 M enum)
  {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)
  {mark : M → M → M} (hm : DefFn2 M mark)
  {rank : M → M → M} {height : M → M} (hk : DefFn2 M rank) (hh : DefFn1 M height)
  (maximum : M → M)
theorem fine_ranks {Z r x y : M}
    (eq : fine hf he hr ht hm hk hh maximum Z r x =
      fine hf he hr ht hm hk hh maximum Z r y)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (h : ∀ i, height (idx i) = ord (K.ht i))
    (pr : ∀ i j, rank (idx i) (idx j) = ord (K.pair i j))
    (e : Fin k ≃ members (length (f x))) (a : Fin k ≃ P.coords) (b : Fin k ≃ Q.coords)
    (ha : ∀ j, (enum (f x) ⬝ₘ enumIdx e j) = idx (a j).val)
    (hb : ∀ j, (enum (f y) ⬝ₘ enumIdx e j) = idx (b j).val) :
    (∀ i : ↥P.coords, K.ht i.val = K.ht ((a.symm.trans b) i).val) ∧
    (∀ i j : ↥P.coords, K.pair i.val j.val =
      K.pair ((a.symm.trans b) i).val ((a.symm.trans b) j).val) := by
  have inj : Function.Injective ord := by
    intro i j eq'
    rcases lt_trichotomy i j with lt|same|gt
    · have u := (lo i j).mpr lt
      rw [eq'] at u
      exact (mem_irreflM _ u).elim
    · exact same
    · have u := (lo j i).mpr gt
      rw [eq'] at u
      exact (mem_irreflM _ u).elim
  obtain ⟨hu,hv⟩ := table_eq hk hh (opairM_inj (opairM_inj eq).2).1
  constructor
  · intro i
    obtain ⟨u,rfl⟩ := a.surjective i
    have z := hu (enumIdx e u) (e u).property
    simp only [ha,hb,h] at z
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using inj z
  · intro i j
    obtain ⟨u,rfl⟩ := a.surjective i
    obtain ⟨v,rfl⟩ := a.surjective j
    have z := hv (enumIdx e u) (enumIdx e v) (e u).property (e v).property
    simp only [ha,hb,pr] at z
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using inj z
#print axioms fine_ranks
end E949.Double
