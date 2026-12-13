import PrepCoding
import PrepShapeMem
import PrepMasterDecode
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def Merge (K : M) : Prop :=
  ∀ p q, Valid K p → Valid K q → ∀ e f,
    IsInjM e (fstM (topCode p)) (omegaM M) →
    IsInjM f (fstM (topCode q)) (omegaM M) → shape p e = shape q f →
    (∀ x, x ∈ₘ fstM (topCode p) → x ∈ₘ fstM (topCode q) → (e ⬝ₘ x) = (f ⬝ₘ x)) →
    Forcing.compat (poset K) p q

noncomputable def coding (K : M) (merge : Merge K) : Coding (conditions K) where
  palette := palette M
  top := fun p => fstM (topCode p)
  shape := shape
  ht := defTop.comp defFn1_fstM
  ds := defShape
  size := cardLeM_trans (palette_bound M) (cardLeM_of_cardEqM (cardM_cardEq _))
  count p hp := (mem_conditions.mp hp).2.1.2.2.2.2.2.1
  mem _ hp _ he := shape_mem (mem_conditions.mp hp) he
  merge p q hp hq := merge p q (mem_conditions.mp hp) (mem_conditions.mp hq)

theorem combined_card [Countable M] {F : M} (t : Tower F) (merge : Merge (κ F)) (D : M)
    {G : Set M} (hG : IsGenericFilter (prodPoset (poset (κ F))
      (Layer.slicePoset D (seq_regular F))) G) :
    IsCardinalM (embedG _ hG (κ F)) :=
  preserve t (coding _ merge) D hG
#print axioms combined_card
end E949.Prep.Code
