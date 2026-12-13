import CHSelect
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Task k from stage i is handled at stage cantorM k i, possibly at i itself. -/
theorem schedule :
    ∃ task : M → M, DefFn1 M task ∧
      (∀ i : M, i ∈ₘ omegaM M → ∀ k : M, k ∈ₘ omegaM M →
        i ⊆ₘ cantorM k i ∧ task (cantorM k i) = opairM k i) ∧
      ∀ n : M, n ∈ₘ omegaM M →
        fstM (task n) ∈ₘ omegaM M ∧ sndM (task n) ∈ₘ omegaM M ∧ sndM (task n) ⊆ₘ n := by
  classical
  let f := fun p : M => cantorM (fstM p) (sndM p)
  have hf : DefFn1 M f := defFn1_fstM.comp2 defFn1_sndM defFn2_cantorM
  let U := omegaM M ×ₘ omegaM M
  let R := imageM U hf
  let z := opairM (emptyM M) (emptyM M)
  obtain ⟨t,ht,spec⟩ := CH.select_internal R U hf.swap (fun _ h => (mem_imageM hf).mp h)
  let task := fun n : M => if n ∈ₘ R then t n else z
  have hd : DefFn1 M task := by
    apply Def2.iff_of_equiv (R := fun n p => (n ∈ₘ R ∧ t n = p) ∨ (¬ n ∈ₘ R ∧ p = z))
    · intro n p
      by_cases h : n ∈ₘ R <;> simp [task,h,eq_comm]
    · exact ((Def2.of_def1_left (Def1.mem_const R)).and ht).or
        ((Def2.of_def1_left (Def1.mem_const R).not).and (Def2.of_def1_right (Def1.eq_const z)))
  have bound : ∀ i k : M, i ∈ₘ omegaM M → k ∈ₘ omegaM M → i ⊆ₘ cantorM k i :=
    fun i k hi hk => addM_le_right hi (triM_mem_omegaM (addM_mem_omegaM hk hi))
  refine ⟨task,hd,?_,?_⟩
  · intro i hi k hk
    have hr : cantorM k i ∈ₘ R := (mem_imageM hf).mpr
      ⟨opairM k i,opairM_mem_prodM.mpr ⟨hk,hi⟩,by simp [f]⟩
    obtain ⟨hmem,he⟩ := spec _ hr
    obtain ⟨a,ha,b,hb,e⟩ := mem_prodM.mp hmem
    rw [e] at he
    simp only [f,fstM_opairM,sndM_opairM] at he
    obtain ⟨rfl,rfl⟩ := cantorM_inj ha hb hk hi he
    exact ⟨bound _ _ hi hk,by simp [task,hr,e]⟩
  · intro n hn
    unfold task
    split
    · next h =>
        obtain ⟨hmem,he⟩ := spec n h
        obtain ⟨a,ha,b,hb,e⟩ := mem_prodM.mp hmem
        rw [e] at he
        simp only [f,fstM_opairM,sndM_opairM] at he
        rw [e,fstM_opairM,sndM_opairM]
        exact ⟨ha,hb,he ▸ bound b a hb ha⟩
    · simp only [z,fstM_opairM,sndM_opairM]
      exact ⟨mem_omegaM_zero,mem_omegaM_zero,fun a h => (notMem_emptyM a h).elim⟩

#print axioms schedule
end E949.Prep
