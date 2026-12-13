import PrepMasterTasks
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- A query may have no response at the current stage. Choose a growth
extension in every case, retaining an answer whenever one exists. -/
theorem fair_chain (A U : M) {tasks : M → M} (d : DefFn1 M tasks)
    (small : ∀ a, a ∈ₘ A → CardLeM (tasks a) (omegaM M))
    (sub : ∀ a, a ∈ₘ A → tasks a ⊆ₘ U)
    (ne : ∀ a, a ∈ₘ A → ∃ y : M, y ∈ₘ tasks a)
    {growth : M → M → Prop} (dg : Def2 M growth)
    (possible : ∀ a, a ∈ₘ A → ∃ b, b ∈ₘ A ∧ growth a b)
    {response : M → M → M → Prop} (dr : Def3 M response)
    (seed : M) (hs : seed ∈ₘ A) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧ (F ⬝ₘ emptyM M) = seed ∧
      (∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ∈ₘ A) ∧
      (∀ n : M, n ∈ₘ omegaM M → growth (F ⬝ₘ n) (F ⬝ₘ succOrdM n)) ∧
      ∀ i : M, i ∈ₘ omegaM M → ∀ u : M, u ∈ₘ tasks (F ⬝ₘ i) →
        ∃ n : M, n ∈ₘ omegaM M ∧ i ⊆ₘ n ∧
          ((∃ b : M, b ∈ₘ A ∧ growth (F ⬝ₘ n) b ∧ response (F ⬝ₘ n) u b) →
            response (F ⬝ₘ n) u (F ⬝ₘ succOrdM n)) := by
  let answer := fun a u : M => ∃ b, b ∈ₘ A ∧ growth a b ∧ response a u b
  have da : Def2 M answer := Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const A)).and
    ((Def3.of_def2_02 dg).and dr))
  let P := fun z b : M => growth (fstM z) b ∧
    (answer (fstM z) (sndM z) → response (fstM z) (sndM z) b)
  have dp : Def2 M P := by
    have x := defFn1_fstM (M := M)
    have y := defFn1_sndM (M := M)
    apply curry₂
    exact (comp₂ dg (x.comp x) y).and ((comp₂ da (x.comp x) (x.comp y)).imp
      (comp₃ dr (x.comp x) (x.comp y) y))
  obtain ⟨f,df,good⟩ := CH.select_internal (A ×ₘ U) A dp (by
    intro p hp
    obtain ⟨a,ha,u,_,rfl⟩ := mem_prodM.mp hp
    simp only [P,fstM_opairM,sndM_opairM]
    by_cases h : answer a u
    · obtain ⟨b,hb,hg,hr⟩ := h
      exact ⟨b,hb,hg,fun _ => hr⟩
    obtain ⟨b,hb,hg⟩ := possible a ha
    exact ⟨b,hb,hg,fun he => (h he).elim⟩)
  let step := fun a u => f (opairM a u)
  have ds : DefFn2 M step := fn₂ (by
    unfold step
    exact (defFn1_fstM.comp2 defFn1_sndM defFn2_opairM).comp df)
  have spec : ∀ a, a ∈ₘ A → ∀ u, u ∈ₘ U → step a u ∈ₘ A ∧ growth a (step a u) ∧
      (answer a u → response a u (step a u)) := by
    intro a ha u hu
    simpa only [P,fstM_opairM,sndM_opairM,step] using good _ (opairM_mem_prodM.mpr ⟨ha,hu⟩)
  obtain ⟨F,hf,hz,domain,run,fair⟩ := run_tasks A U d small sub ne ds
    (fun a ha u hu => (spec a ha u hu).1) seed hs
  refine ⟨F,hf,hz,domain,?_,?_⟩
  · intro n hn
    obtain ⟨u,hu,e⟩ := run n hn
    rw [e]
    exact (spec _ (domain n hn) u hu).2.1
  · intro i hi u hu
    obtain ⟨n,hn,hsub,e⟩ := fair i hi u hu
    refine ⟨n,hn,hsub,?_⟩
    rw [e]
    exact (spec _ (domain n hn) u (sub _ (domain i hi) _ hu)).2.2

#print axioms fair_chain
end E949.Prep
