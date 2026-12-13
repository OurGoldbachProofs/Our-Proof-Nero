import IsoAdvance
import IsoExtract
import IsoGlobal
import IsoScale
import Finite949
import CHCardinal

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Iso

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- Two internally equinumerous uncountable rational vector spaces in
a well-founded model admit an internal additive bijection. The size bound
on each partial graph uses the size of its own index, allowing singular κ. -/
theorem internal_iso (A : Presentation N X) (B : Presentation N Y)
    (wf : WellFounded (L_ZFC.Mem (M := N)))
    {κ : N} (hk : IsCardinalM κ) (hu : omegaM N ∈ₘ κ)
    (ca : CardEqM κ A.U) (cb : CardEqM κ B.U) :
    ∃ e : N, IsBijM e A.U B.U ∧ ∀ x, x ∈ₘ A.U → ∀ y, y ∈ₘ A.U →
      (e ⬝ₘ A.add x y) = B.add (e ⬝ₘ x) (e ⬝ₘ y) := by
  obtain ⟨i₁,h₁⟩ := ca
  obtain ⟨i₂,h₂⟩ := cb
  let C := A.prod B
  obtain ⟨Q,dQ,hQ,count⟩ := scale_relation C.U C.e C.inj C.rep C.add
    C.definable C.law (by
      intro n hn
      obtain ⟨k,hk⟩ := standard_nat wf n hn
      exact ⟨k,hk.symm⟩)
  have lines : Lines C Q := ⟨dQ,hQ,count⟩
  obtain ⟨K,valid,cover⟩ := global_graph κ C.U (C.e 0) i₁ i₂ C.add Q
    wf hk hu C.definable dQ (advance A B lines hk h₁ h₂)
  exact ⟨K,extract A B h₁ h₂ valid cover⟩

theorem uncountable (F : CompleteOrderedFieldM N) : omegaM N ∈ₘ cardM F.R := by
  have not_small : ¬ CardLeM F.R (omegaM N) := by
    intro h
    obtain ⟨x,hx⟩ := outside_countable F h
    exact hx x.mem
  have eq := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq F.R))
  rcases ord_trichotomy omegaM_isOrdinal (cardM_isCardinal F.R).1 with h | h | h
  · exact h
  · exact (not_small (by rw [h]; exact eq)).elim
  · exact (not_small (cardLeM_trans eq (cardLeM_of_subM (omegaM_isOrdinal.1 _ h)))).elim

/-- In the extension it suffices to compare internal cardinalities. -/
theorem identify (A : Presentation N X) (wf : WellFounded (L_ZFC.Mem (M := N)))
    (F : CompleteOrderedFieldM N) (eq : CardEqM A.U F.R) :
    ∃ e : N, IsBijM e A.U F.R ∧ ∀ x, x ∈ₘ A.U → ∀ y, y ∈ₘ A.U →
      (e ⬝ₘ A.add x y) = (F.add ⬝ₘ opairM (e ⬝ₘ x) (e ⬝ₘ y)) :=
  internal_iso A (Presentation.field F) wf (cardM_isCardinal F.R) (uncountable F)
    (cardEqM_trans (cardM_cardEq F.R) (cardEqM_symm eq)) (cardM_cardEq F.R)

#print axioms internal_iso
#print axioms identify
end E949.Iso
