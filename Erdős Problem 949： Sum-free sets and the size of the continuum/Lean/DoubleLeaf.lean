import DoubleOuter
import PrepSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ E : M} {branch : M → M} {mark : M → M → M}
    {height closed : M → M} {coarse : M → M → M → M} {fine : M → M → M}
    {Q : M} {b low maximum exactPalette typePalette : M → M}
    (h : Input κ E branch mark height closed coarse fine Q b low maximum exactPalette typePalette)


local notation "ω₁" => succCardM (omegaM M)
private theorem max_two {x y : M} (hx : x ∈ₘ ω₁) (hy : y ∈ₘ ω₁) :
    (x ∪ₘ y) ∈ₘ ω₁ := by
  have o := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  have ox := isOrdinalM_mem o hx
  have oy := isOrdinalM_mem o hy
  rcases ord_trichotomy ox oy with lt|eq|gt
  · have e : (x ∪ₘ y) = y := extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim
      (oy.1 _ lt _) id,fun hz => mem_unionM.mpr (.inr hz)⟩
    rwa [e]
  · subst y
    have e : (x ∪ₘ x) = x := extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim id id,
      fun hz => mem_unionM.mpr (.inr hz)⟩
    rwa [e]
  · have e : (x ∪ₘ y) = x := extM fun z => ⟨fun hz => (mem_unionM.mp hz).elim id
      (ox.1 _ gt _),fun hz => mem_unionM.mpr (.inl hz)⟩
    rwa [e]

include h in
theorem Input.systemLeaf {rank : M → M → M} {cover : M → M → M → Prop}
    (leaf : Prep.Leaf κ height (fun u v c => rank u v = c) cover)
    (d : M → M) (hd : ∀ r, r ⊆ₘ κ → IsFiniteM r → d r ∈ₘ ω₁) :
    ∃ I R : M, ∃ size group root top : M → M, ∃ m k : M,
      System κ E I R size group root top branch mark height closed coarse fine ∧
      IsRegularCardM k ∧
      (∀ (A B : M) (a b : M → M) (z : M), CardLeM k A → CardLtM k B →
        DefFn1 M a → DefFn1 M b → (∀ i, i ∈ₘ A → a i ⊆ₘ κ) → (∀ j, j ∈ₘ B → b j ⊆ₘ κ) →
        Prep.Blocks A a → Prep.Blocks B b → Prep.High A a height m → Prep.High B b height m →
        (∀ i j, i ∈ₘ A → j ∈ₘ B → ∀ x, x ∈ₘ a i → ¬ x ∈ₘ b j) →
        z ∈ₘ ω₁ →
        ∃ i j, i ∈ₘ A ∧ j ∈ₘ B ∧ ∀ x, x ∈ₘ (a i) → ∀ y, y ∈ₘ (b j) →
          (∀ t, t ∈ₘ R → cover x y t) ∧ ∃ c, rank x y = c ∧ z ∈ₘ c) ∧
      (∀ i, i ∈ₘ I → m ∈ₘ i ∧ k ∈ₘ size i) ∧ ∀ i, i ∈ₘ I → d R ∈ₘ i := by
  classical
  unfold Prep.Leaf at leaf
  letI : Nonempty M := ⟨κ⟩
  choose! m k hm reg hk L using leaf
  obtain ⟨I,R,size,group,root,top,s,gt⟩ := h.system (fun r => m r ∪ₘ d r) k
    (fun r hr => max_two (hm r (mem_finSubM.mp hr).1 (mem_finSubM.mp hr).2)
      (hd r (mem_finSubM.mp hr).1 (mem_finSubM.mp hr).2))
    (fun r hr => hk r (mem_finSubM.mp hr).1 (mem_finSubM.mp hr).2)
  have sub : R ⊆ₘ κ := by
    obtain ⟨e,he⟩ := cardEqM_symm s.many
    have hi := appM_mem he.1.1 (succCardM_spec omegaM_isCardinal).2.2.1
    obtain ⟨f,hf⟩ := cardEqM_symm (s.card _ hi)
    have hx := appM_mem hf.1.1 (s.large _ hi)
    exact subM_trans (s.rootSub _ hi) (subM_trans (s.inBranch _ hi _ hx) (s.branchSub _ hi _ hx))
  have split : ∀ i, i ∈ₘ I → m R ∈ₘ i ∧ d R ∈ₘ i := by
    intro i hi
    have oi := isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 (s.indices _ hi)
    have ou := isOrdinalM_mem oi (gt _ hi).1
    have u := oi.1 _ (gt _ hi).1
    have a := (ord_sub_iff (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1
      (hm R sub s.finite)) ou).mp (fun _ ha => mem_unionM.mpr (.inl ha))
    have b' := (ord_sub_iff (isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1
      (hd R sub s.finite)) ou).mp (fun _ ha => mem_unionM.mpr (.inr ha))
    exact ⟨a.elim (u _) (fun e => e.symm ▸ (gt _ hi).1),
      b'.elim (u _) (fun e => e.symm ▸ (gt _ hi).1)⟩
  exact ⟨I,R,size,group,root,top,m R,k R,s,reg R sub s.finite,L R sub s.finite,
    fun i hi => ⟨(split i hi).1,(gt i hi).2⟩,fun i hi => (split i hi).2⟩

#print axioms Input.systemLeaf
end E949.Double
