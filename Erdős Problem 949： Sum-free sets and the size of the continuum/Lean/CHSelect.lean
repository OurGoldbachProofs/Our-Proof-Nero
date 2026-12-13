import CHGreedy
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Uniform separation with an internal parameter. -/
theorem fiber_def (U : N) {P : N → N → Prop} (hP : Def2 N P) :
    DefFn1 N (fun l => sepM U (Def1.of_def2_left l hP)) := by
  apply Def2.iff_of_equiv (R := fun l A => ∀ x, x ∈ₘ A ↔ x ∈ₘ U ∧ P l x)
  · intro l A
    constructor
    · intro h
      exact extM (fun x => (mem_sepM (Def1.of_def2_left l hP)).trans (h x).symm)
    · rintro rfl x
      exact mem_sepM _
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const U)).and (Def3.of_def2_02 hP)))

theorem family_mem_def {A : N → N} (hA : DefFn1 N A) :
    Def2 N (fun l x => x ∈ₘ A l) := by
  apply Def2.iff_of_equiv (R := fun l x => ∃ B, A l = B ∧ x ∈ₘ B)
  · intro l x; simp
  · exact Def2.ex_of_def3 ((Def3.of_def2_02 hA).and (Def3.of_def2_12 Def2.mem))

/-- An internal choice function picks a witness uniformly from each
nonempty definable fiber. The choice function is an allowed parameter. -/
theorem select_internal (R U : N) {P : N → N → Prop} (hP : Def2 N P)
    (nonempty : ∀ l, l ∈ₘ R → ∃ x, x ∈ₘ U ∧ P l x) :
    ∃ A : N → N, DefFn1 N A ∧ ∀ l, l ∈ₘ R → A l ∈ₘ U ∧ P l (A l) := by
  let family := fun l => sepM U (Def1.of_def2_left l hP)
  have hf : DefFn1 N family := fiber_def U hP
  have total : ∀ Y, Y ∈ₘ imageM R hf → ∃ x, x ∈ₘ Y := by
    intro Y hY
    obtain ⟨l,hl,rfl⟩ := (mem_imageM hf).mp hY
    obtain ⟨x,hx⟩ := nonempty l hl
    exact ⟨x,(mem_sepM (Def1.of_def2_left l hP)).mpr hx⟩
  obtain ⟨f,_,choice⟩ := choiceM total
  refine ⟨fun l => f ⬝ₘ family l, hf.comp (DefFn2.fix_left defFn2_appM f), ?_⟩
  intro l hl
  exact (mem_sepM (Def1.of_def2_left l hP)).mp
    (choice (family l) ((mem_imageM hf).mpr ⟨l,hl,rfl⟩))

/-- Simultaneous internal maximal independent subsets of the family C. -/
theorem greedy_select (R : N) {C D : N → N → Prop} (hC : Def2 N C) (hD : Def2 N D)
    (sub : ∀ l, l ∈ₘ R → ∀ x, C l x → x ∈ₘ R)
    (sym : ∀ l, l ∈ₘ R → ∀ x, C l x → ∀ y, C l y → D x y → D y x)
    (loop : ∀ l, l ∈ₘ R → ∀ x, C l x → ¬ D x x) :
    ∃ A : N → N, DefFn1 N A ∧ Def2 N (fun l x => x ∈ₘ A l) ∧
      ∀ l, l ∈ₘ R → A l ⊆ₘ R ∧ (∀ x, x ∈ₘ A l → C l x) ∧
        (∀ x, x ∈ₘ A l → ∀ y, y ∈ₘ A l → ¬ D x y) ∧
        ∀ x, C l x → ¬ x ∈ₘ A l → ∃ y, y ∈ₘ A l ∧ D x y := by
  let acceptable := fun l A =>
    (∀ x, x ∈ₘ A → C l x) ∧
    (∀ x, x ∈ₘ A → ∀ y, y ∈ₘ A → ¬ D x y) ∧
    ∀ x, C l x → ¬ x ∈ₘ A → ∃ y, y ∈ₘ A ∧ D x y
  have independent : Def1 N (fun A => ∀ x, x ∈ₘ A → ∀ y, y ∈ₘ A → ¬ D x y) :=
    Def1.all_of_def2 (Def2.mem.swap.imp (Def2.all_of_def3
      ((Def3.of_def2_02 Def2.mem.swap).imp (Def3.of_def2_12 hD.not))))
  have neighbor : Def2 N (fun A x => ∃ y, y ∈ₘ A ∧ D x y) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 hD))
  have defn : Def2 N acceptable :=
    (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02 hC))).and
      ((Def2.of_def1_right independent).and (Def2.all_of_def3
        ((Def3.of_def2_02 hC).imp ((Def3.of_def2_12 Def2.mem.swap.not).imp
          (Def3.of_def2_12 neighbor)))))
  have total : ∀ l, l ∈ₘ R → ∃ A, A ∈ₘ powersetM R ∧ acceptable l A := by
    intro l hl
    let Y := sepM R (Def1.of_def2_left l hC)
    have hy : ∀ x, x ∈ₘ Y ↔ C l x := fun x =>
      (mem_sepM (Def1.of_def2_left l hC)).trans
        ⟨fun h => h.2,fun h => ⟨sub l hl x h,h⟩⟩
    obtain ⟨A,ha,free,maximal⟩ := greedy_internal Y D hD
      (fun x hx y hy' => sym l hl x ((hy x).mp hx) y ((hy y).mp hy'))
      (fun x hx => loop l hl x ((hy x).mp hx))
    have candidate : ∀ x, x ∈ₘ A → C l x := fun x hx => (hy x).mp (ha x hx)
    exact ⟨A,mem_powersetM.mpr (fun x hx => sub l hl x (candidate x hx)),candidate,
      free,fun x hx => maximal x ((hy x).mpr hx)⟩
  obtain ⟨A,defA,hA⟩ := select_internal R (powersetM R) defn total
  exact ⟨A,defA,family_mem_def defA,fun l hl => ⟨mem_powersetM.mp (hA l hl).1,(hA l hl).2⟩⟩

#print axioms greedy_select
end E949.CH
