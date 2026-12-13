import PrepMasterFusion
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem enumerate_tasks (A U : M) {tasks : M → M} (d : DefFn1 M tasks)
    (small : ∀ a, a ∈ₘ A → CardLeM (tasks a) (omegaM M))
    (sub : ∀ a, a ∈ₘ A → tasks a ⊆ₘ U)
    (ne : ∀ a, a ∈ₘ A → ∃ y : M, y ∈ₘ tasks a) :
    ∃ t : M → M, DefFn1 M t ∧ ∀ a, a ∈ₘ A →
      (∀ n : M, n ∈ₘ omegaM M → (t a ⬝ₘ n) ∈ₘ tasks a) ∧
      ∀ y : M, y ∈ₘ tasks a → ∃ n : M, n ∈ₘ omegaM M ∧ (t a ⬝ₘ n) = y := by
  let P := fun a f : M => IsFuncM f (omegaM M) (tasks a) ∧
    ∀ y : M, y ∈ₘ tasks a → ∃ n : M, n ∈ₘ omegaM M ∧ (f ⬝ₘ n) = y
  have dp : Def2 M P := by
    apply curry₂
    have x := defFn1_fstM (M := M)
    have y := defFn1_sndM (M := M)
    apply (comp₃ def3_isFuncM y (DefFn1.const (omegaM M)) (x.comp d)).and
    apply all_def
    apply (comp₂ Def2.mem y (x.comp (x.comp d))).imp
    apply ex_def
    exact (Def1.comp_fn y (Def1.mem_const (omegaM M))).and
      (((x.comp (x.comp y)).comp2 y defFn2_appM).eq_fn (x.comp y))
  obtain ⟨t,dt,good⟩ := CH.select_internal A (powersetM (omegaM M ×ₘ U)) dp (by
    intro a ha
    obtain ⟨f,hf,onto⟩ := exists_surj_of_cardLeM (small a ha) (ne a ha)
    refine ⟨f,mem_powersetM.mpr ?_,hf,onto⟩
    intro p hp
    obtain ⟨n,hn,b,hb,rfl⟩ := mem_prodM.mp (hf.1 p hp)
    exact opairM_mem_prodM.mpr ⟨hn,sub a ha b hb⟩)
  exact ⟨t,dt,fun a ha => ⟨fun _ hn => appM_mem (good a ha).2.1 hn,(good a ha).2.2⟩⟩

theorem run_tasks (A U : M) {tasks : M → M} (d : DefFn1 M tasks)
    (small : ∀ a, a ∈ₘ A → CardLeM (tasks a) (omegaM M))
    (sub : ∀ a, a ∈ₘ A → tasks a ⊆ₘ U)
    (ne : ∀ a, a ∈ₘ A → ∃ y : M, y ∈ₘ tasks a)
    {step : M → M → M} (ds : DefFn2 M step)
    (closed : ∀ a : M, a ∈ₘ A → ∀ u : M, u ∈ₘ U → step a u ∈ₘ A)
    (seed : M) (hs : seed ∈ₘ A) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧ (F ⬝ₘ emptyM M) = seed ∧
      (∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ∈ₘ A) ∧
      (∀ n : M, n ∈ₘ omegaM M → ∃ u : M, u ∈ₘ U ∧
        (F ⬝ₘ succOrdM n) = step (F ⬝ₘ n) u) ∧
      ∀ i : M, i ∈ₘ omegaM M → ∀ u : M, u ∈ₘ tasks (F ⬝ₘ i) →
        ∃ n : M, n ∈ₘ omegaM M ∧ i ⊆ₘ n ∧ (F ⬝ₘ succOrdM n) = step (F ⬝ₘ n) u := by
  obtain ⟨t,dt,ht⟩ := enumerate_tasks A U d small sub ne
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  obtain ⟨F,hf,hz,hnext,fair⟩ := fusion seed
    (x.comp2 (((y.comp x).comp dt).comp2 (y.comp y) defFn2_appM) ds)
  simp only [fstM_opairM,sndM_opairM] at hnext fair
  have all : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ∈ₘ A := by
    have pred : Def1 M (fun n => ∀ k : M, k ∈ₘ succOrdM n → (F ⬝ₘ k) ∈ₘ A) := by
      apply all_def
      exact (comp₂ Def2.mem y (x.comp defFn1_succOrdM)).imp
        (Def1.comp_fn (y.comp (DefFn2.fix_left defFn2_appM F)) (Def1.mem_const A))
    have h := omegaM_ind pred (by
      intro k hk
      rcases mem_succOrdM.mp hk with rfl|he
      · rwa [hz]
      · exact (notMem_emptyM _ he).elim) (by
      intro n hn ih k hk
      rcases mem_succOrdM.mp hk with rfl|h
      · obtain ⟨i,j,hio,hi,hj,eq⟩ := hnext n hn
        have him : i ∈ₘ succOrdM n := by
          have hoi := isOrdinalM_mem omegaM_isOrdinal hio
          rcases (ord_sub_iff hoi (isOrdinalM_mem omegaM_isOrdinal hn)).mp hi with h|h
          · exact mem_succOrdM.mpr (.inr h)
          · exact mem_succOrdM.mpr (.inl h)
        rw [eq]
        exact closed _ (ih n (mem_succOrdM.mpr (.inl rfl))) _
          (sub _ (ih i him) _ ((ht _ (ih i him)).1 _ hj))
      · exact ih k h)
    exact fun n hn => h n hn n (mem_succOrdM.mpr (.inl rfl))
  refine ⟨F,hf,hz,all,?_,?_⟩
  · intro n hn
    obtain ⟨i,j,hio,hi,hj,eq⟩ := hnext n hn
    exact ⟨_,sub _ (all i hio) _ ((ht _ (all i hio)).1 _ hj),eq⟩
  · intro i hi u hu
    obtain ⟨k,hk,rfl⟩ := (ht _ (all i hi)).2 u hu
    exact fair i hi k hk

#print axioms run_tasks
end E949.Prep
