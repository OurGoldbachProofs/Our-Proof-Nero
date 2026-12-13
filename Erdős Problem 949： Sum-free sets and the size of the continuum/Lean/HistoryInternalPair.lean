import DeltaCross
import DoubleSystem
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Work inside the ground model. The metatheoretic cardinality of M
does not occur in the argument. -/
theorem omegaOneSubset {A : M} (h : CardLeM (succCardM (omegaM M)) A) :
    ∃ J, J ⊆ₘ A ∧ CardEqM J (succCardM (omegaM M)) := by
  obtain ⟨f,hf⟩ := h
  let μ := succCardM (omegaM M)
  have d := DefFn2.fix_left defFn2_appM f
  let J := imageM μ d
  have mem : ∀ z, z ∈ₘ μ → (f ⬝ₘ z) ∈ₘ J := fun z hz =>
    (mem_imageM d).mpr ⟨z,hz,rfl⟩
  refine ⟨J,?_,cardEqM_symm ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (mem_imageM d).mp hx
    exact appM_mem hf.1 hz
  · refine ⟨mkFuncM μ d,⟨isFuncM_mkFuncM d mem,?_⟩,?_⟩
    · intro x hx y hy eq
      rw [appM_mkFuncM d mem hx,appM_mkFuncM d mem hy] at eq
      exact hf.2 _ hx _ hy eq
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := (mem_imageM d).mp hy
      exact ⟨z,hz,appM_mkFuncM d mem hz⟩

variable {κ E I R : M} {size group root top branch : M → M}
    {mark : M → M → M} {height closed : M → M}
    {coarse : M → M → M → M} {fine : M → M → M} {colour : M → M → M → Prop}
    (sys : System κ E I R size group root top branch mark height closed coarse fine)

include sys in
theorem System.group_high_pair (strong : Prep.Strong κ colour) {i : M} (hi : i ∈ₘ I) :
    ∃ x y, x ∈ₘ group i ∧ y ∈ₘ group i ∧ x ≠ y ∧
      fine (root i) x = fine (root i) y ∧
      CrossAbove colour (top i) (root i) (branch x) (branch y) := by
  have large : CardLeM (succCardM (omegaM M)) (group i) :=
    cardLeM_trans (cardLeM_of_subM ((sys.reg i hi).1.1.1.1 _ (sys.large i hi)))
      (cardLeM_of_cardEqM (cardEqM_symm (sys.card i hi)))
  obtain ⟨J,sub,eq⟩ := omegaOneSubset large
  obtain ⟨x,y,hx,hy,ne,cross⟩ := delta_cross strong (sys.topCountable i hi) (root i)
    J eq branch sys.defBranch (fun x hx => sys.branchSub i hi x (sub x hx))
    (fun x hx => sys.branchFinite i hi x (sub x hx))
    (fun x y hx hy => sys.delta i hi x y (sub x hx) (sub y hy))
  exact ⟨x,y,sub x hx,sub y hy,ne,sys.sameFine i hi x y (sub x hx) (sub y hy),cross⟩

#print axioms System.group_high_pair
end E949.Double
