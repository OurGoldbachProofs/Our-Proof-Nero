import Internal949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- The enumeration and all accepted vertices belong to the model.
One sentinel outside C represents every rejected vertex. -/
theorem greedy_internal (C : N) (D : N → N → Prop) (hD : Def2 N D)
    (sym : ∀ x, x ∈ₘ C → ∀ y, y ∈ₘ C → D x y → D y x)
    (loop : ∀ x, x ∈ₘ C → ¬ D x x) :
    ∃ A : N, A ⊆ₘ C ∧ (∀ x, x ∈ₘ A → ∀ y, y ∈ₘ A → ¬ D x y) ∧
      ∀ x, x ∈ₘ C → ¬ x ∈ₘ A → ∃ y, y ∈ₘ A ∧ D x y := by
  classical
  obtain ⟨α,hα,e,he⟩ := well_order_exists C
  let next : N → N := fun f => e ⬝ₘ domM f
  let reject : N → Prop := fun f => ∃ y, y ∈ₘ ranM f ∧ y ∈ₘ C ∧ D (next f) y
  let G : N → N := fun f => if reject f then C else next f
  have hn : DefFn1 N next := defFn1_domM.comp (DefFn2.fix_left defFn2_appM e)
  have hr : Def1 N reject := by
    have r : Def2 N (fun f y => y ∈ₘ ranM f) := by
      apply Def2.iff_of_equiv (R := fun f y => ∃ z, ranM f = z ∧ y ∈ₘ z)
      · intro f y; simp
      · exact Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12 Def2.mem))
    have d : Def2 N (fun f y => D (next f) y) := by
      apply Def2.iff_of_equiv (R := fun f y => ∃ z, next f = z ∧ D z y)
      · intro f y; simp
      · exact Def2.ex_of_def3 ((Def3.of_def2_02 hn).and (Def3.of_def2_12 hD.swap))
    exact Def1.ex_of_def2 (r.and ((Def2.of_def1_right (Def1.mem_const C)).and d))
  have hg : DefFn1 N G := by
    apply Def2.iff_of_equiv (R := fun f y => (reject f ∧ y = C) ∨ (¬ reject f ∧ next f = y))
    · intro f y
      by_cases h : reject f <;> simp [G,h,eq_comm]
    · exact ((Def2.of_def1_left hr).and (Def2.of_def1_right (Def1.eq_const C))).or
        ((Def2.of_def1_left hr.not).and hn)
  obtain ⟨f,hf⟩ := transfinite_rec hg α hα
  let A := C ∩ₘ ranM f
  have sub : A ⊆ₘ C := fun _ h => (mem_interM.mp h).1
  have at_step : ∀ i, i ∈ₘ α → next (restrictM f i) = e ⬝ₘ i := by
    intro i hi
    unfold next
    rw [domM_eq_of_isFuncM (isFuncM_restrict hf.2.1 (hα.1 i hi))]
  have index : ∀ x, x ∈ₘ A → ∃ i, i ∈ₘ α ∧ (f ⬝ₘ i) = x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_ranM.mp (mem_interM.mp hx).2
    exact ⟨i,(opairM_mem_prodM.mp (hf.2.1.1 _ hi)).1,appM_eq_of_mem hf.2.1 hi⟩
  have earlier : ∀ i j, i ∈ₘ α → j ∈ₘ α → i ∈ₘ j → (f ⬝ₘ i) ∈ₘ C →
      (f ⬝ₘ j) ∈ₘ C → ¬ D (f ⬝ₘ j) (f ⬝ₘ i) := by
    intro i j hi hj hij hci hcj hd
    have heq := hf.2.2 j hj
    dsimp only [G] at heq
    split_ifs at heq with h
    · exact mem_irreflM C (heq ▸ hcj)
    · apply h
      refine ⟨f ⬝ₘ i,mem_ranM.mpr ⟨i,mem_restrictM.mpr
        ⟨opairM_appM_mem hf.2.1 hi,i,hij,_,rfl⟩⟩,hci,?_⟩
      rw [← heq]; exact hd
  refine ⟨A,sub,?_,?_⟩
  · intro x hx y hy hd
    obtain ⟨i,hi,rfl⟩ := index x hx
    obtain ⟨j,hj,rfl⟩ := index y hy
    rcases ord_trichotomy (isOrdinalM_mem hα hi) (isOrdinalM_mem hα hj) with hij|rfl|hji
    · exact earlier i j hi hj hij (sub _ hx) (sub _ hy) (sym _ (sub _ hx) _ (sub _ hy) hd)
    · exact loop _ (sub _ hx) hd
    · exact earlier j i hj hi hji (sub _ hy) (sub _ hx) hd
  · intro x hx hna
    obtain ⟨i,hi,hei⟩ := he.2 x hx
    have heq := hf.2.2 i hi
    dsimp only [G] at heq
    split_ifs at heq with h
    · obtain ⟨y,hy,hcy,hd⟩ := h
      obtain ⟨j,hj⟩ := mem_ranM.mp hy
      rw [at_step i hi,hei] at hd
      exact ⟨y,mem_interM.mpr ⟨hcy,mem_ranM.mpr ⟨j,(mem_restrictM.mp hj).1⟩⟩,hd⟩
    · rw [at_step i hi,hei] at heq
      exact (hna (mem_interM.mpr ⟨hx,mem_ranM.mpr
        ⟨i,heq ▸ opairM_appM_mem hf.2.1 hi⟩⟩)).elim

#print axioms greedy_internal
end E949.CH
