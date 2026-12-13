import PrepMasterSpec
import PrepMasterAbove
import PrepMasterMatch
import PrepSeed
import PrepLimit
import PrepLimitMonotone
import PrepShapeRequest
import PrepListLB
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem prodRight {P Q : ForcingPoset M} {x y a : M}
    (ha : a ∈ₘ (prodPoset P Q).P) (h : ple P x (fstM a)) (g : ple Q y (sndM a)) :
    ple (prodPoset P Q) (opairM x y) a := by
  obtain ⟨i,_,j,_,rfl⟩ := mem_prodM.mp ha
  rw [fstM_opairM] at h
  rw [sndM_opairM] at g
  exact ple_prodPoset_iff.mpr ⟨h,g⟩

set_option maxHeartbeats 1000000 in
theorem general_master [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ : M} (Q : ForcingPoset M) (large : ¬ CardLeM κ (omegaM M))
    (closed : IsKappaClosedM Q (succCardM (omegaM M))) : GeneralMaster κ Q := by
  intro d R dr anti p hp
  obtain ⟨⟨a,ha,hd⟩,possible⟩ := seed_growth Q large p hp d
  obtain ⟨F,hf,zero,st,g,fair⟩ := matrix_fusion defFn1_fstM
    (fun _ hx => ((mem_states Q).mp hx).2.2) (grows_def Q) possible (responds_def dr) a ha
  have good := fun n hn => (mem_states Q).mp (st n hn)
  have valid := fun n hn => (good n hn).2.2
  have mem := fun n hn => (good n hn).1
  obtain ⟨b,s⟩ := limit_spec wf hf valid g
  obtain ⟨l,hl,lower,small⟩ := Lists.lower_bound (poset κ) Q closed hf mem
    (fun n hn => (g n hn).1)
  have mb := mem_poset.mpr (.inr s.valid)
  have lead : ple (poset κ) b (fstM (F ⬝ₘ emptyM M)) :=
    ple_poset.mpr ⟨⟨mb,mem_poset.mpr (.inr (valid _ mem_omegaM_zero))⟩,
      .inr ⟨s.valid.ne_empty,s.seed⟩⟩
  have base := ple_trans _ (prodRight (mem _ mem_omegaM_zero) lead
    (lower _ mem_omegaM_zero)) (good _ mem_omegaM_zero).2.1
  have high : (Order.succ d).val ∈ₘ sndM (topCode b) :=
    (s.ranks _).mpr ⟨_,mem_omegaM_zero,by rwa [zero]⟩
  refine ⟨opairM b l,ranM F,fstM (topCode b),ple_mem_left _ base,base,?_,small,?_,
    s.valid.2.1.2.2.2.2.2.1,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff hf).mp hy
    exact mem i hi
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff hf).mp hy
    rw [sndM_opairM]
    exact lower i hi
  intro q hq j hj hR
  have mq := ple_mem_left _ hq
  have parts : ple (poset κ) (fstM q) b ∧ ple Q (sndM q) l := by
    obtain ⟨x,_,y,_,rfl⟩ := mem_prodM.mp mq
    rw [fstM_opairM,sndM_opairM]
    exact ple_prodPoset_iff.mp hq
  obtain ⟨ne,ext⟩ := (ple_poset.mp parts.1).2.resolve_left s.valid.ne_empty
  have vq := (mem_poset.mp (ple_mem_left _ parts.1)).resolve_left ne
  obtain ⟨i,z,hi,req,sub,cov⟩ := request_exists wf s vq ext hj (s.monotone valid g)
  obtain ⟨n,hn,_,response⟩ := fair i hi _ req
  have below := fun r hr => ple_trans Q parts.2 (lower r hr)
  have h := response ⟨q,(mem_states Q).mpr ⟨mq,ple_trans _ hq base,vq⟩,
    grows_above s (valid n hn) hn vq ext (below n hn),by
      simp only [responds,traceV,traceE,forbid,encodeRequest,fstM_opairM,sndM_opairM]
      exact ⟨anti j _ _ _ (fun _ hx => (mem_interM.mp hx).2) hR,
        fun _ hx => (mem_interM.mp hx).1, fun _ hx => (mem_interM.mp hx).1,
        fun y hy x hx hxy => mem_interM.mpr ⟨hx,s.valid.2.1.2.1 _ (sub y hy).1 x hxy⟩⟩⟩
  have hs := mem_omegaM_succ hn
  obtain ⟨t,_,tq,ts,cross⟩ := master_match (c := Order.succ d) wf s (valid _ hs) hs vq ext cov h high
  refine ⟨_,insideV b (fstM q),opairM t (sndM q),
    (CHStage.range_iff hf).mpr ⟨_,hs,rfl⟩,?_,
    prodRight mq tq (ple_refl Q (ple_mem_left _ parts.2)),
    prodRight (mem _ hs) ts (below _ hs),?_⟩
  · simpa only [traceV,encodeRequest,fstM_opairM,sndM_opairM] using h.1
  · rw [fstM_opairM]
    exact cross

#print axioms general_master
end E949.Prep.Code
