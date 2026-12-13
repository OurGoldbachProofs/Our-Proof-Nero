import IsoCode
import IsoValid
import CHClosureFamily

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X : Type*} [AddCommGroup X] [Module ℚ X] (A : Presentation N X)

theorem seed {Q : N → N → Prop}
    (hq : ∀ x y : X, Q (A.e x) (A.e y) ↔ ∃ r : ℚ, y = r • x)
    {H : N} (hh : Valid A.U (A.e 0) A.add Q H) :
    ∃ K : N, H ⊆ₘ K ∧ Valid A.U (A.e 0) A.add Q K ∧ A.e 0 ∈ₘ K ∧
      (∀ μ, IsInfCardinalM μ → CardLeM H μ → CardLeM K μ) := by
  rcases hh.2.1 with hz | rfl
  · exact ⟨H,subM_refl _,hh,hz,fun _ _ h => h⟩
  let K := pairM (A.e 0) (A.e 0)
  have hz : A.e 0 ∈ₘ K := mem_pairM.mpr (Or.inl rfl)
  have unique : ∀ x, x ∈ₘ K → x = A.e 0 := fun _ hx => (mem_pairM.mp hx).elim id id
  refine ⟨K,emptyM_sub _,⟨?_,Or.inl hz,?_,?_,?_⟩,hz,?_⟩
  · intro x hx
    rw [unique x hx]
    exact A.mem 0
  · intro x hx y hy
    rw [unique x hx,unique y hy,A.law,zero_add]
    exact hz
  · intro x hx y hy h
    obtain ⟨v,rfl⟩ := (A.rep y).mp hy
    rw [unique x hx] at h
    obtain ⟨r,hr⟩ := (hq 0 v).mp h
    rw [hr,smul_zero]
    exact hz
  · intro x hx y hy _
    exact (unique x hx).trans (unique y hy).symm
  · intro μ hμ _
    exact cardLeM_trans (CH.countable_singleton (A.e 0)) (cardLeM_of_subM hμ.2)

#print axioms seed
end E949.Iso
