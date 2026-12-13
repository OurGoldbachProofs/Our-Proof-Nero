import Mathlib
import Internal949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Rational scalar closure requires only the field operations on the carrier.
The ambient model need not be transitive. -/
theorem submodule_of_closed (F : CompleteOrderedFieldM N) (X : Set (ElemM F))
    (hz : 0 ∈ X) (ho : 1 ∈ X)
    (ha : ∀ x ∈ X, ∀ y ∈ X, x+y ∈ X)
    (hm : ∀ x ∈ X, ∀ y ∈ X, x*y ∈ X)
    (hn : ∀ x ∈ X, -x ∈ X)
    (hi : ∀ x ∈ X, x ≠ 0 → x⁻¹ ∈ X) :
    ∃ W : Submodule ℚ (ElemM F), (W : Set (ElemM F)) = X := by
  let K : Subfield (ElemM F) := {
    carrier := X
    zero_mem' := hz
    one_mem' := ho
    add_mem' := fun {_ _} hx hy => ha _ hx _ hy
    mul_mem' := fun {_ _} hx hy => hm _ hx _ hy
    neg_mem' := fun {_} hx => hn _ hx
    inv_mem' := by
      intro x hx
      by_cases he : x = 0
      · simpa [he] using hz
      · exact hi x hx he }
  have hq : ∀ r : ℚ, (r : ElemM F) ∈ K := by
    intro r
    rw [Rat.cast_def]
    exact K.div_mem (K.intCast_mem _) (by simpa using K.intCast_mem (r.den : ℤ))
  refine ⟨{ carrier := X, zero_mem' := hz,
            add_mem' := fun {_ _} hx hy => ha _ hx _ hy,
            smul_mem' := ?_ },rfl⟩
  intro r x hx
  rw [Rat.smul_def]
  exact hm _ (hq r) _ hx

/-- Internal Skolem closure under the two operations and inverse witnesses
suffices for the external rational vector-space argument. -/
theorem submodule_of_internal (F : CompleteOrderedFieldM N) {K : N}
    (sub : K ⊆ₘ F.R) (hz : F.zero ∈ₘ K) (ho : F.one ∈ₘ K)
    (ha : ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.add ⬝ₘ opairM a b) ∈ₘ K)
    (hm : ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.mul ⬝ₘ opairM a b) ∈ₘ K)
    (hn : ∀ a : N, a ∈ₘ K → ∃ b : N, b ∈ₘ K ∧ (F.add ⬝ₘ opairM a b) = F.zero)
    (hi : ∀ a : N, a ∈ₘ K → a ≠ F.zero → ∃ b : N, b ∈ₘ K ∧ (F.mul ⬝ₘ opairM a b) = F.one) :
    ∃ W : Submodule ℚ (ElemM F), (W : Set (ElemM F)) = carrier F K := by
  apply submodule_of_closed F (carrier F K) hz ho
    (fun x hx y hy => ha x.val y.val hx hy) (fun x hx y hy => hm x.val y.val hx hy)
  · intro x hx
    obtain ⟨b,hb,h⟩ := hn x.val hx
    let y : ElemM F := ⟨b,sub b hb⟩
    have he : x + y = 0 := ElemM.ext h
    rw [show -x = y from neg_eq_of_add_eq_zero_right he]
    exact hb
  · intro x hx hne
    obtain ⟨b,hb,h⟩ := hi x.val hx (fun h => hne (ElemM.ext h))
    let y : ElemM F := ⟨b,sub b hb⟩
    have he : x * y = 1 := ElemM.ext h
    rw [show x⁻¹ = y from inv_eq_of_mul_eq_one_right he]
    exact hb

#print axioms submodule_of_closed
#print axioms submodule_of_internal
end E949.CH

