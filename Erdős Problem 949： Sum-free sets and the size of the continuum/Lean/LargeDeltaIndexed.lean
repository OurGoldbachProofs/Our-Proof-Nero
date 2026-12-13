import LargeDelta

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder

namespace E949.LargeDelta

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Definable indexing allows repetitions. A large fibre can be retained
whole. In the other case internal choice selects representatives of a
Δ-system in the range. -/
theorem indexed {κ I : M} (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (size : CardEqM I κ) {f : M → M} (hf : DefFn1 M f)
    (fin : ∀ i, i ∈ₘ I → IsFiniteM (f i)) :
    ∃ J r : M, J ⊆ₘ I ∧ CardEqM J κ ∧
      ∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r := by
  have eq_size : ∀ J, J ⊆ₘ I → CardLeM κ J → CardEqM J κ :=
    fun _ sub => cardLeM_antisymm (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_of_cardEqM size))
  by_cases big : CardLeM κ (imageM I hf)
  · have finite : ∀ s, s ∈ₘ imageM I hf → IsFiniteM s := by
      intro s hs
      obtain ⟨i,hi,rfl⟩ := (mem_imageM hf).mp hs
      exact fin i hi
    obtain ⟨B,r,sub,large,ds⟩ := unindexed reg unc big finite
    have existsIndex : ∀ s, s ∈ₘ B → ∃ i, i ∈ₘ I ∧ f i = s :=
      fun s hs => (mem_imageM hf).mp (sub s hs)
    obtain ⟨g,hg,choice⟩ := CH.select_internal B I (P := fun s i => f i = s) hf.swap existsIndex
    let J := imageM B hg
    have js : J ⊆ₘ I := by
      intro i hi
      obtain ⟨s,hs,rfl⟩ := (mem_imageM hg).mp hi
      exact (choice s hs).1
    have jl : CardLeM κ J := by
      have maps : ∀ s, s ∈ₘ B → g s ∈ₘ J := fun s hs => (mem_imageM hg).mpr ⟨s,hs,rfl⟩
      apply cardLeM_trans large
      refine ⟨mkFuncM B hg,isFuncM_mkFuncM hg maps,?_⟩
      intro x hx y hy h
      rw [appM_mkFuncM hg maps hx,appM_mkFuncM hg maps hy] at h
      exact (choice x hx).2.symm.trans ((congrArg f h).trans (choice y hy).2)
    refine ⟨J,r,js,eq_size J js jl,?_⟩
    intro i j hi hj ne
    obtain ⟨s,hs,rfl⟩ := (mem_imageM hg).mp hi
    obtain ⟨t,ht,rfl⟩ := (mem_imageM hg).mp hj
    rw [(choice s hs).2,(choice t ht).2]
    exact ds s t hs ht (fun h => ne (congrArg g h))
  · have fibers := CH.fiber_def I (P := fun s i => f i = s) hf.swap
    obtain ⟨s,_,large⟩ := large_class reg unc (cardLeM_of_cardEqM (cardEqM_symm size)) big fibers
      (fun i hi => ⟨f i,(mem_imageM hf).mpr ⟨i,hi,rfl⟩,(mem_sepM _).mpr ⟨hi,rfl⟩⟩)
    let J := sepM I (Def1.of_def2_left s hf.swap)
    have js : J ⊆ₘ I := fun _ h => ((mem_sepM _).mp h).1
    have val : ∀ i, i ∈ₘ J → f i = s := fun _ h => ((mem_sepM _).mp h).2
    refine ⟨J,s,js,eq_size J js large,?_⟩
    intro i j hi hj _
    rw [val i hi,val j hj]
    exact extM fun x => by rw [mem_interM]; exact and_self_iff

#print axioms indexed
end E949.LargeDelta
