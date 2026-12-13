import PrepLimitReal
import PrepLimitUnion
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem limit_spec [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ F : M} {Q : ForcingPoset M}
    (hf : IsFuncM F (omegaM M) (ranM F))
    (valid : ∀ n, n ∈ₘ omegaM M → Valid κ (fstM (F ⬝ₘ n)))
    (g : ∀ n, n ∈ₘ omegaM M → grows Q (F ⬝ₘ n) (F ⬝ₘ succOrdM n)) :
    ∃ b, LimitSpec κ F b := by
  let p : ℕ → M := fun i => fstM (F ⬝ₘ natToM M i)
  have vp : ∀ i, Valid κ (p i) := fun i => valid _ (natToM_mem_omegaM i)
  choose a hp using fun i => (vp i).rep wf
  have dt : DefFn1 M topSet := (defFn1_fstM.comp defTop).comp defFn1_fstM
  have dr : DefFn1 M height := (defFn1_fstM.comp defTop).comp defFn1_sndM
  have dn : DefFn1 M family := defFn1_fstM.comp defNode
  let X := limitSet F topSet dt
  let N := limitSet F family dn
  have cr : limitSet F height dr ∈ₘ succCardM (omegaM M) := by
    apply level_limitSet hf dr
    intro n hn
    obtain ⟨i,rfl⟩ := standard_nat wf n hn
    change sndM (topCode (p i)) ∈ₘ _
    rw [(hp i).rank]
    exact (a i).top.2.property
  let u : Level M := ⟨_,cr⟩
  have above : ∀ i, (a i).top.2 < u := by
    intro i
    change (a i).top.2.val ∈ₘ limitSet F height dr
    rw [← (hp i).rank]
    exact (mem_limitSet hf dr).mpr ⟨_,mem_omegaM_succ (natToM_mem_omegaM i),
      (g _ (natToM_mem_omegaM i)).2.2.2.2.1⟩
  have cx : CardLeM X (omegaM M) := by
    apply count_limitSet hf dt
    intro n hn
    obtain ⟨i,rfl⟩ := standard_nat wf n hn
    exact (hp i).smallTop
  have cn : CardLeM N (omegaM M) := by
    apply count_limitSet hf dn
    intro n hn
    obtain ⟨i,rfl⟩ := standard_nat wf n hn
    exact (hp i).smallNodes
  have nat : ∀ {proj : M → M} (d : DefFn1 M proj) (x : M),
      x ∈ₘ limitSet F proj d ↔ ∃ i : ℕ, x ∈ₘ proj (F ⬝ₘ natToM M i) := by
    intro proj d x
    rw [mem_limitSet hf d]
    constructor
    · rintro ⟨n,hn,hx⟩
      obtain ⟨i,rfl⟩ := standard_nat wf n hn
      exact ⟨i,hx⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,natToM_mem_omegaM i,hi⟩
  have e : ∀ n, EndExtension (a n).nodes (a (n+1)).nodes := by
    intro n
    have h := g _ (natToM_mem_omegaM n)
    exact step_nodes (hp n) (hp (n+1)) h.2.1 h.2.2.2.2.2
  have grow : ∀ n, (a n).top.1 ⊂ (a (n+1)).top.1 := by
    intro n
    have h := g _ (natToM_mem_omegaM n)
    exact step_strict (hp n) (hp (n+1)) h.2.2.1 h.2.2.2.1
  obtain ⟨b,vb,seed,active,bt,bn,each⟩ :=
    cap_code u vp hp e grow above cx cn (nat dt) (nat dn)
  refine ⟨b,vb,seed,active,?_,?_,?_,?_⟩
  · intro x
    rw [bt,fstM_opairM]
    exact mem_limitSet hf dt
  · intro r
    rw [bt,sndM_opairM]
    exact mem_limitSet hf dr
  · intro z hz hne
    rw [bn,mem_insertM] at hz
    exact (mem_limitSet hf dn).mp (hz.resolve_left (by rwa [bt] at hne))
  · intro n hn
    obtain ⟨i,rfl⟩ := standard_nat wf n hn
    refine ⟨(each i).1,(each i).2.1,?_,(each i).2.2⟩
    change sndM (topCode (p i)) ∈ₘ _
    rw [bt,sndM_opairM,(hp i).rank]
    exact above i

#print axioms limit_spec
end E949.Prep.Code
