import PrepCodedCC
import PrepCombined
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
structure Coding (P : M) where
  palette : M
  top : M → M
  shape : M → M → M
  ht : DefFn1 M top
  ds : DefFn2 M shape
  size : CardLeM palette (powersetM (omegaM M))
  count : ∀ p, p ∈ₘ P → CardLeM (top p) (omegaM M)
  mem : ∀ p, p ∈ₘ P → ∀ e, IsInjM e (top p) (omegaM M) → shape p e ∈ₘ palette
  merge : ∀ p q, p ∈ₘ P → q ∈ₘ P → ∀ e f, IsInjM e (top p) (omegaM M) →
      IsInjM f (top q) (omegaM M) → shape p e = shape q f →
      (∀ x, x ∈ₘ top p → x ∈ₘ top q → (e ⬝ₘ x) = (f ⬝ₘ x)) →
      Forcing.compat (Code.appendTop P) p q

variable {F P : M} (t : Tower F) (c : Coding P)
include t c
theorem stage_cc {i : M} (hi : i ∈ₘ index M) :
    IsKappaCCM (Code.appendTop P) (F ⬝ₘ i) := by
  rw [t.step i hi]
  exact coded_cc _ _ c.ht c.ds c.size c.count c.mem c.merge _

theorem preserve [Countable M] (D : M) {G : Set M}
    (hG : IsGenericFilter (prodPoset (Code.appendTop P)
      (Layer.slicePoset D (seq_regular F))) G) :
    IsCardinalM (embedG _ hG (κ F)) :=
  t.joint_preserved D _ (fun _ hi => stage_cc t c hi) hG

#print axioms preserve
end E949.Prep
