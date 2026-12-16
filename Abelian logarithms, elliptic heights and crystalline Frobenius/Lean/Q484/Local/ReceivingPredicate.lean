import Mathlib

namespace Q484.Local
open Finset
open scoped Classical

variable {W U I : Type*} (recv : Finset W) (accept : ↥recv → I → Prop)

def receivingPredicate (other : U → W → I → Prop) (u : U) (w : W) (i : I) : Prop :=
  if h : w ∈ recv then accept ⟨w,h⟩ i else other u w i

@[simp] theorem receivingPredicate_recv (other : U → W → I → Prop) (u : U)
    (v : ↥recv) (i : I) :
    receivingPredicate recv accept other u v.val i ↔ accept v i := by
  simp [receivingPredicate, v.property]

theorem receivingPredicate_other (other : U → W → I → Prop) (u : U)
    (w : W) (hw : w ∉ recv) (i : I) :
    receivingPredicate recv accept other u w i ↔ other u w i := by
  simp [receivingPredicate, hw]

variable {P A : Type*}

theorem receivingPredicate_hrecv (other : (P → A) → W → I → Prop)
    (incidence : Finset (P → A)) :
    ∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) i, accept v i →
      receivingPredicate recv accept other f v.val i :=
  fun f _ _ v i => (receivingPredicate_recv recv accept other f v i).mpr

theorem receivingPredicate_hother [Fintype P] [Add I]
    (other : (P → A) → W → I → Prop) (incidence : Finset (P → A))
    (shift : A → I) (bound : ℕ)
    (h : ∀ f ∉ incidence, Function.Injective f → ∀ w ∉ recv, ∀ x,
      (univ.filter fun i => ¬ other f w (x + shift (f i))).card ≤ bound) :
    ∀ f ∉ incidence, Function.Injective f → ∀ w ∉ recv, ∀ x,
      (univ.filter fun i => ¬ receivingPredicate recv accept other f w (x + shift (f i))).card ≤ bound := by
  intro f hf hi w hw x
  simpa only [receivingPredicate_other recv accept other f w hw] using h f hf hi w hw x

theorem receivingPredicate_hfin (other : U → W → I → Prop) (u : U)
    {Weight : Type*} {R : ↥recv → I → Prop} {Nonneg Budget : Weight → Prop}
    {T Z : Weight → W → I → Prop}
    (hrecv : ∀ v i, accept v i → R v i)
    (hother : ∃ weight, Nonneg weight ∧ Budget weight ∧
      (∀ w ∉ recv, ∀ i, other u w i → T weight w i) ∧
      ∀ w ∉ recv, ∀ i, other u w i → Z weight w i) :
    (∀ v : ↥recv, ∀ i, receivingPredicate recv accept other u v.val i → R v i) ∧
    ∃ weight, Nonneg weight ∧ Budget weight ∧
      (∀ w ∉ recv, ∀ i, receivingPredicate recv accept other u w i → T weight w i) ∧
      ∀ w ∉ recv, ∀ i, receivingPredicate recv accept other u w i → Z weight w i := by
  obtain ⟨weight, hnonneg, hbudget, ht, hz⟩ := hother
  exact ⟨fun v i hi => hrecv v i ((receivingPredicate_recv recv accept other u v i).mp hi),
    weight, hnonneg, hbudget,
    fun w hw i hi => ht w hw i ((receivingPredicate_other recv accept other u w hw i).mp hi),
    fun w hw i hi => hz w hw i ((receivingPredicate_other recv accept other u w hw i).mp hi)⟩

end Q484.Local
