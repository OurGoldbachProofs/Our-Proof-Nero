import Mathlib

namespace Q473Plus.Exact.Words

open scoped commutatorElement

variable {n : ℕ} {R : Type*} [AddCommGroup R]

/-- The action of I + E_ij on the standard module and of its inverse
transpose on the dual. Only addition in the coefficient group is used. -/
def shear (i j : Fin n) (x : (Fin n → R) × (Fin n → R)) :
    (Fin n → R) × (Fin n → R) :=
  (fun a => x.1 a + if a = i then x.1 j else 0,
   fun a => x.2 a - if a = j then x.2 i else 0)

theorem shear_commute (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : (Fin n → R) × (Fin n → R)) :
    shear i k (shear k j x) = shear i j (shear k j (shear i k x)) := by
  apply Prod.ext <;> funext a <;>
    simp [shear,hij,hik,hjk,hij.symm,hik.symm,hjk.symm] <;>
    split_ifs <;> abel

theorem third_index (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, i ≠ k ∧ j ≠ k := by
  by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩,fun e => h0.1 (congrArg Fin.val e),fun e => h0.2 (congrArg Fin.val e)⟩
  by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩,fun e => h1.1 (congrArg Fin.val e),fun e => h1.2 (congrArg Fin.val e)⟩
  have h2 : i.val ≠ 2 ∧ j.val ≠ 2 := by omega
  exact ⟨⟨2,by omega⟩,fun e => h2.1 (congrArg Fin.val e),fun e => h2.2 (congrArg Fin.val e)⟩

variable {G : Type*} [Group G] [MulAction G ((Fin n → R) × (Fin n → R))]

theorem shear_derived (hn : 3 ≤ n)
    (lift : ∀ i j : Fin n, i ≠ j → ∃ g : G,
      ∀ x : (Fin n → R) × (Fin n → R), g • x = shear i j x)
    (h : ℕ) (i j : Fin n) (hij : i ≠ j) :
    ∃ g ∈ Subgroup.derivedSeries G h,
      ∀ x : (Fin n → R) × (Fin n → R), g • x = shear i j x := by
  induction h generalizing i j with
  | zero =>
    obtain ⟨g,hg⟩ := lift i j hij
    exact ⟨g,by simp [Subgroup.derivedSeries],hg⟩
  | succ h ih =>
    obtain ⟨k,hik,hjk⟩ := third_index hn i j
    obtain ⟨a,ha,ea⟩ := ih i k hik
    obtain ⟨b,hb,eb⟩ := ih k j hjk.symm
    refine ⟨⁅a,b⁆,?_,?_⟩
    · rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    · intro x
      have e (z : (Fin n → R) × (Fin n → R)) :
          a • (b • z) = shear i j (b • (a • z)) := by
        simp only [ea,eb]
        exact shear_commute i j k hij hik hjk z
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, e,
        smul_inv_smul,smul_inv_smul]

/-- This applies in particular with R = ZMod (ℓ^m), including ℓ = 2.
Only lifts of the elementary transformations are required. -/
theorem away_fixed_zero (hn : 3 ≤ n)
    (lift : ∀ i j : Fin n, i ≠ j → ∃ g : G,
      ∀ x : (Fin n → R) × (Fin n → R), g • x = shear i j x)
    (h : ℕ) (x : (Fin n → R) × (Fin n → R))
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) : x = 0 := by
  have all (i j : Fin n) (hij : i ≠ j) : shear i j x = x := by
    obtain ⟨g,hg,eg⟩ := shear_derived hn lift h i j hij
    exact (eg x).symm.trans (fixed g hg)
  apply Prod.ext
  · funext i
    obtain ⟨j,hij,_⟩ := third_index hn i i
    have e := congrFun (congrArg Prod.fst (all j i hij.symm)) j
    simpa [shear] using e
  · funext i
    obtain ⟨j,hij,_⟩ := third_index hn i i
    have e := congrFun (congrArg Prod.snd (all i j hij)) j
    simpa [shear] using e

end Q473Plus.Exact.Words
