import EarlierRoot
import DoubleSystem
import PrepSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  (sys : System κ E I R size group root top branch mark height closed coarse fine)
  {rank : M → M → M}

variable (heightOrd : ∀ u, u ∈ₘ κ → IsOrdinalM (height u))
include sys heightOrd in
theorem petals {i A : M} (hi : i ∈ₘ I) (sub : A ⊆ₘ group i)
    {m : M} (hm : m ∈ₘ i) :
    DefFn1 M (fun x => branch x \ₘ root i) ∧
    (∀ x, x ∈ₘ A → (branch x \ₘ root i) ⊆ₘ κ) ∧
    Prep.Blocks A (fun x => branch x \ₘ root i) ∧
    Prep.High A (fun x => branch x \ₘ root i) height m := by
  refine ⟨sys.defBranch.comp (DefFn2.fix_right defFn2_sdiffM _),?_,⟨?_,?_⟩,?_⟩
  · intro x hx a ha
    exact sys.branchSub i hi x (sub _ hx) a (mem_sdiffM.mp ha).1
  · intro x hx
    exact isFiniteM_of_subM (fun _ h => (mem_sdiffM.mp h).1)
      (sys.branchFinite i hi x (sub _ hx))
  · intro x y hx hy ne a ha hb
    apply (mem_sdiffM.mp ha).2
    rw [← sys.delta i hi x y (sub _ hx) (sub _ hy) ne]
    exact mem_interM.mpr ⟨(mem_sdiffM.mp ha).1,(mem_sdiffM.mp hb).1⟩
  · intro x hx
    refine ⟨⟨_,sys.marked i hi x (sub _ hx)⟩,?_⟩
    intro a ha
    exact (heightOrd a (sys.branchSub i hi x (sub _ hx) a (mem_sdiffM.mp ha).1)).1 _
      (sys.high i hi x (sub _ hx) a ha) _ hm

include sys heightOrd in
theorem choose_leaves {cover : M → M → M → Prop}
    {m k : M} (hk : IsRegularCardM k)
    (L : ∀ (A B : M) (a b : M → M) (d : M), CardLeM k A → CardLtM k B →
      DefFn1 M a → DefFn1 M b → (∀ i, i ∈ₘ A → a i ⊆ₘ κ) → (∀ j, j ∈ₘ B → b j ⊆ₘ κ) →
      Prep.Blocks A a → Prep.Blocks B b → Prep.High A a height m → Prep.High B b height m →
      (∀ i j, i ∈ₘ A → j ∈ₘ B → ∀ x, x ∈ₘ a i → ¬ x ∈ₘ b j) →
      d ∈ₘ succCardM (omegaM M) →
      ∃ i j, i ∈ₘ A ∧ j ∈ₘ B ∧ ∀ x, x ∈ₘ a i → ∀ y, y ∈ₘ b j →
        (∀ z, z ∈ₘ R → cover x y z) ∧ ∃ c, rank x y = c ∧ d ∈ₘ c)
    (sufficient : ∀ i, i ∈ₘ I → m ∈ₘ i ∧ k ∈ₘ size i)
    {i j A B : M} (hi : i ∈ₘ I) (hj : j ∈ₘ I) (ij : i ∈ₘ j)
    (a : A ⊆ₘ group i) (b : B ⊆ₘ group j)
    (ca : CardEqM A (size i)) (cb : CardEqM B (size j)) :
    ∃ x y, x ∈ₘ A ∧ y ∈ₘ B ∧ ∀ u, u ∈ₘ (branch x \ₘ root i) →
      ∀ v, v ∈ₘ (branch y \ₘ root j) →
      (∀ z, z ∈ₘ R → cover u v z) ∧ top j ∈ₘ rank u v := by
  obtain ⟨mi,ki⟩ := sufficient i hi
  obtain ⟨mj,kj⟩ := sufficient j hj
  obtain ⟨da,sa,ba,ha⟩ := petals sys heightOrd hi a mi
  obtain ⟨db,sb,bb,hb⟩ := petals sys heightOrd hj b mj
  have le : CardLeM k A := cardLeM_trans (cardLeM_of_subM
    ((sys.reg i hi).1.1.1.1 _ ki)) (cardLeM_of_cardEqM (cardEqM_symm ca))
  have lt : CardLtM k B := by
    rw [← cardM_lt_iff,cardM_eq_self hk.1.1,cardM_eq_iff.mpr cb,cardM_eq_self (sys.reg j hj).1.1]
    exact kj
  obtain ⟨x,y,hx,hy,h⟩ := L A B _ _ (top j) le lt da db sa sb ba bb ha hb (by
    intro x y hx hy u hu hv
    have ne : i ≠ j := fun e => mem_irreflM j (e ▸ ij)
    apply (mem_sdiffM.mp hu).2
    apply sys.rootSub i hi
    rw [← sys.cross i j hi hj ne x (a _ hx) y (b _ hy)]
    exact mem_interM.mpr ⟨(mem_sdiffM.mp hu).1,(mem_sdiffM.mp hv).1⟩) (sys.topCountable j hj)
  refine ⟨x,y,hx,hy,?_⟩
  intro u hu v hv
  obtain ⟨hz,c,rfl,gt⟩ := h u hu v hv
  exact ⟨hz,gt⟩
#print axioms choose_leaves
end E949.Double
