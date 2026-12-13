import IsoValid
import IsoRec
import IsoStep
import IsoBound

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

private theorem valid_prefix {κ U zero i₁ i₂ i f : N} {add : N → N → N} {Q : N → N → Prop}
    (hf : IsFuncM f κ (powersetM U)) (hi : i ⊆ₘ κ) (ord : IsOrdinalM i)
    (steps : ∀ j, j ∈ₘ i →
      RawStep U zero i₁ i₂ add Q j (sUnionM (ranM (restrictM f j))) (f ⬝ₘ j)) :
    Valid U zero add Q (sUnionM (ranM (restrictM f i))) := by
  let H := sUnionM (ranM (restrictM f i))
  have incl : ∀ j, j ∈ₘ i → (f ⬝ₘ j) ⊆ₘ H :=
    fun j hj z hz => (mem_prefix hf hi).mpr ⟨j,hj,hz⟩
  have inc : ∀ j, j ∈ₘ i → ∀ k, k ∈ₘ j → (f ⬝ₘ k) ⊆ₘ (f ⬝ₘ j) := by
    intro j hj k hk z hz
    exact (steps j hj).1 z
      ((mem_prefix hf (subM_trans (ord.1 j hj) hi)).mpr ⟨k,hk,hz⟩)
  have both : ∀ x, x ∈ₘ H → ∀ y, y ∈ₘ H →
      ∃ j, j ∈ₘ i ∧ x ∈ₘ (f ⬝ₘ j) ∧ y ∈ₘ (f ⬝ₘ j) := by
    intro x hx y hy
    obtain ⟨j,hj,hxj⟩ := (mem_prefix hf hi).mp hx
    obtain ⟨k,hk,hyk⟩ := (mem_prefix hf hi).mp hy
    rcases ord_trichotomy (isOrdinalM_mem ord hj) (isOrdinalM_mem ord hk) with h|rfl|h
    · exact ⟨k,hk,inc k hk j h x hxj,hyk⟩
    · exact ⟨j,hj,hxj,hyk⟩
    · exact ⟨j,hj,hxj,inc j hj k h y hyk⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := (mem_prefix hf hi).mp hx
    exact mem_powersetM.mp (appM_mem hf (hi j hj)) x hxj
  · by_cases h : ∃ j, j ∈ₘ i
    · obtain ⟨j,hj⟩ := h
      exact Or.inl (incl j hj zero (steps j hj).2.1)
    · right
      apply eq_emptyM_iff.mpr
      intro z hz
      obtain ⟨j,hj,_⟩ := (mem_prefix hf hi).mp hz
      exact h ⟨j,hj⟩
  · intro x hx y hy
    obtain ⟨j,hj,hxj,hyj⟩ := both x hx y hy
    exact incl j hj _ ((steps j hj).2.2.1 x hxj y hyj)
  · intro x hx y hy hq
    obtain ⟨j,hj,hxj⟩ := (mem_prefix hf hi).mp hx
    exact incl j hj y ((steps j hj).2.2.2.1 x hxj y hy hq)
  · intro x hx y hy
    obtain ⟨j,hj,hxj,hyj⟩ := both x hx y hy
    exact (steps j hj).2.2.2.2.1 x hxj y hyj

/-- An internal back-and-forth recursion. At each ordinal i we prove a size
bound for every infinite cardinal covering i. Thus the construction works
even when the final cardinal is singular. -/
theorem global_graph (κ U zero i₁ i₂ : N) (add : N → N → N) (Q : N → N → Prop)
    (wf : WellFounded (fun x y : N => x ∈ₘ y)) (hk : IsCardinalM κ)
    (hu : omegaM N ∈ₘ κ) (ha : DefFn2 N add) (hq : Def2 N Q)
    (step : ∀ i, i ∈ₘ κ → ∀ H, Valid U zero add Q H →
      (∃ μ : N, IsInfCardinalM μ ∧ μ ∈ₘ κ ∧ CardLeM H μ) →
      ∃ K : N, K ⊆ₘ U ∧ RawStep U zero i₁ i₂ add Q i H K) :
    ∃ K : N, Valid U zero add Q K ∧ ∀ i, i ∈ₘ κ →
      (∃ x, x ∈ₘ K ∧ fstM x = (i₁ ⬝ₘ i)) ∧ (∃ y, y ∈ₘ K ∧ sndM y = (i₂ ⬝ₘ i)) := by
  obtain ⟨f,hf,next⟩ := recursion (U := U) hk.1 (defRawStep U zero i₁ i₂ ha hq)
  have stages : ∀ i, i ∈ₘ κ →
      RawStep U zero i₁ i₂ add Q i (sUnionM (ranM (restrictM f i))) (f ⬝ₘ i) ∧
      ∀ μ : N, IsInfCardinalM μ → CardLeM i μ → CardLeM (f ⬝ₘ i) μ := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      intro hi
      have sub := hk.1.1 i hi
      have ord := isOrdinalM_mem hk.1 hi
      have val := valid_prefix hf sub ord (fun j hj => (ih j hj (sub j hj)).1)
      have bound : ∀ μ : N, IsInfCardinalM μ → CardLeM i μ →
          CardLeM (sUnionM (ranM (restrictM f i))) μ := by
        intro μ hμ hle
        apply prefix_bound hf sub hμ hle
        intro j hj
        exact (ih j hj (sub j hj)).2 μ hμ (cardLeM_trans (cardLeM_of_subM (ord.1 j hj)) hle)
      obtain ⟨μ,hμ,hlt,hle⟩ := smaller_bound hk hu hi
      have ready := step i hi _ val ⟨μ,hμ,hlt,bound μ hμ hle⟩
      have done := next i hi _ rfl ready
      exact ⟨done,fun ν hν size => done.2.2.2.2.2.2.2 ν hν (bound ν hν size)⟩
  refine ⟨_,valid_prefix hf (subM_refl κ) hk.1 (fun i hi => (stages i hi).1),?_⟩
  intro i hi
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,_⟩ := (stages i hi).1.2.2.2.2.2
  exact ⟨⟨x,(mem_prefix hf (subM_refl κ)).mpr ⟨i,hi,hx⟩,ex⟩,
         ⟨y,(mem_prefix hf (subM_refl κ)).mpr ⟨i,hi,hy⟩,ey⟩⟩

#print axioms global_graph
end E949.Iso
