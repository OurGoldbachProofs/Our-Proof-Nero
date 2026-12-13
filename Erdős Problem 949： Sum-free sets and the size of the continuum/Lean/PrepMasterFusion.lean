import PrepMasterSchedule
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem fusion (seed : M) {step : M → M} (d : DefFn1 M step) :
    ∃ F : M, IsFuncM F (omegaM M) (ranM F) ∧ (F ⬝ₘ emptyM M) = seed ∧
      (∀ n : M, n ∈ₘ omegaM M → ∃ i k : M, i ∈ₘ omegaM M ∧ i ⊆ₘ n ∧ k ∈ₘ omegaM M ∧
        (F ⬝ₘ succOrdM n) = step (opairM (F ⬝ₘ n) (opairM (F ⬝ₘ i) k))) ∧
      ∀ i : M, i ∈ₘ omegaM M → ∀ k : M, k ∈ₘ omegaM M →
        ∃ n : M, n ∈ₘ omegaM M ∧ i ⊆ₘ n ∧
          (F ⬝ₘ succOrdM n) = step (opairM (F ⬝ₘ n) (opairM (F ⬝ₘ i) k)) := by
  classical
  obtain ⟨task,ht,fair,ok⟩ := schedule (M := M)
  let prev := fun f : M => sUnionM (domM f)
  let next := fun f : M => step (opairM (f ⬝ₘ prev f)
    (opairM (f ⬝ₘ sndM (task (prev f))) (fstM (task (prev f)))))
  let g := fun f : M => if domM f = emptyM M then seed else next f
  have dp : DefFn1 M prev := defFn1_domM.comp defFn1_sUnionM
  have dn : DefFn1 M next := by
    have ha := dp.comp ht
    exact ((id_def.comp2 dp defFn2_appM).comp2
      ((id_def.comp2 (ha.comp defFn1_sndM) defFn2_appM).comp2
        (ha.comp defFn1_fstM) defFn2_opairM) defFn2_opairM).comp d
  have dg : DefFn1 M g := by
    have h := Def1.comp_fn (defFn1_domM (M := M)) (Def1.eq_const (emptyM M))
    apply Def2.iff_of_equiv (R := fun f y =>
      (domM f = emptyM M ∧ y = seed) ∨ (domM f ≠ emptyM M ∧ next f = y))
    · intro f y
      by_cases e : domM f = emptyM M <;> simp [g,e,eq_comm]
    · exact ((Def2.of_def1_left h).and (Def2.of_def1_right (Def1.eq_const seed))).or
        ((Def2.of_def1_left h.not).and dn)
  obtain ⟨F,_,hf,recF⟩ := transfinite_rec dg (omegaM M) omegaM_isOrdinal
  have dom : ∀ n : M, n ∈ₘ omegaM M → domM (restrictM F n) = n :=
    fun n hn => domM_eq_of_isFuncM (isFuncM_restrict hf (omegaM_isOrdinal.1 n hn))
  have eqn : ∀ n : M, n ∈ₘ omegaM M →
      (F ⬝ₘ succOrdM n) = step (opairM (F ⬝ₘ n)
        (opairM (F ⬝ₘ sndM (task n)) (fstM (task n)))) := by
    intro n hn
    have hn' := mem_omegaM_succ hn
    have mem : n ∈ₘ succOrdM n := mem_succOrdM.mpr (.inl rfl)
    have ne : succOrdM n ≠ emptyM M := fun e => notMem_emptyM n (e ▸ mem)
    have un : sUnionM (succOrdM n) = n := by
      apply extM
      intro a
      rw [mem_sUnionM]
      constructor
      · rintro ⟨b,hb,ha⟩
        rcases mem_succOrdM.mp hb with rfl|h
        · exact ha
        · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 b h a ha
      · exact fun h => ⟨n,mem,h⟩
    have si : sndM (task n) ∈ₘ succOrdM n := by
      obtain ⟨_,hi,sub⟩ := ok n hn
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hi)
        (isOrdinalM_mem omegaM_isOrdinal hn)).mp sub with h|h
      · exact mem_succOrdM.mpr (.inr h)
      · exact mem_succOrdM.mpr (.inl h)
    rw [recF _ hn']
    simp only [g,next,prev,dom _ hn',if_neg ne,un,
      appM_restrict hf (omegaM_isOrdinal.1 _ hn') mem,
      appM_restrict hf (omegaM_isOrdinal.1 _ hn') si]
  refine ⟨F,hf,?_,?_,?_⟩
  · rw [recF _ mem_omegaM_zero]
    simp only [g,dom _ mem_omegaM_zero,if_true]
  · intro n hn
    exact ⟨_,_,(ok n hn).2.1,(ok n hn).2.2,(ok n hn).1,eqn n hn⟩
  · intro i hi k hk
    have h := fair i hi k hk
    refine ⟨_,cantorM_mem_omegaM hk hi,h.1,?_⟩
    rw [eqn _ (cantorM_mem_omegaM hk hi),h.2,fstM_opairM,sndM_opairM]

#print axioms fusion
end E949.Prep

