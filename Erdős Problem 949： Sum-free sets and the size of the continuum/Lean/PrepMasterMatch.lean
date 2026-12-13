import PrepMasterCompat
import PrepShapeTrace
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem master_match [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ F b q n j z a : M} {R : M → M → M → Prop} {c : Level M}
    (s : LimitSpec κ F b) (vn : Valid κ (fstM (F ⬝ₘ n))) (hn : n ∈ₘ omegaM M)
    (vq : Valid κ q) (ext : Stronger q b)
    (cov : ∀ y, y ∈ₘ sideCode q → sndM y ∈ₘ sndM (topCode b) →
      ∃ t, t ∈ₘ z ∧ (fstM (topCode b) ∩ₘ fstM y) ⊆ₘ fstM t)
    (resp : responds R a (encodeRequest j (insideV b q) (insideE b q) z) (F ⬝ₘ n))
    (hc : c.val ∈ₘ sndM (topCode b)) :
    ∃ u, Valid κ u ∧ ple (poset κ) u q ∧ ple (poset κ) u (fstM (F ⬝ₘ n)) ∧
      ∀ i, i ∈ₘ vertCode q → ¬ i ∈ₘ fstM (topCode b) →
        ∀ k, k ∈ₘ vertices (F ⬝ₘ n) → ¬ k ∈ₘ insideV b q → i ≠ k ∧ coloured u i k c := by
  obtain ⟨_,ζ,_,eq⟩ := s.valid.top_mem
  have hz : sndM (topCode b) = ζ.val := by rw [eq,sndM_opairM]
  have active : topCode b ∈ₘ sideCode q := ext.2.2.2.1 _ s.active
  have act : opairM (fstM (topCode b)) ζ.val ∈ₘ sideCode q := by
    rw [eq,fstM_opairM]
    rwa [eq] at active
  obtain ⟨fs,sub,lt,back⟩ := s.extendsEach n hn
  have inside : vertices (F ⬝ₘ n) ⊆ₘ fstM (topCode b) :=
    subM_trans vn.2.1.2.2.1 sub
  simp only [responds,traceV,traceE,forbid,encodeRequest,fstM_opairM,sndM_opairM] at resp
  obtain ⟨_,tv,te,avoid⟩ := resp
  rw [hz] at hc lt
  have back' : ∀ y, y ∈ₘ nodeCode q → fstM y ⊆ₘ topSet (F ⬝ₘ n) →
      y ∈ₘ family (F ⬝ₘ n) := by
    intro y hy small
    exact back y (ext.2.2.2.2.2 y hy (subM_trans small sub)) small
  have clean : ∀ y, y ∈ₘ sideCode q → sndM y ∈ₘ ζ.val →
      ∀ i, i ∈ₘ vertices (F ⬝ₘ n) → i ∈ₘ fstM y → i ∈ₘ vertCode q := by
    intro y hy low i hi mem
    obtain ⟨t,ht,cover⟩ := cov y hy (hz.symm ▸ low)
    exact (mem_interM.mp (avoid _ ht i hi
      (cover i (mem_interM.mpr ⟨inside i hi,mem⟩)))).1
  obtain ⟨u,vu,l,r,col⟩ := master_compat wf vq vn act (subM_trans fs ext.1) back'
    sub lt (fun i hi hx => tv _ (mem_interM.mpr ⟨hi,hx⟩))
    (fun i k d hi hk h => te _ (insideE_mem vq active hi hk h)) clean (c := c) hc
  exact ⟨u,vu,l,r,fun i hi hx k hk hn' => ⟨fun e => hx (e.symm ▸ inside k hk),col i hi hx k hk
    (fun h => hn' (mem_interM.mpr ⟨h,inside _ hk⟩))⟩⟩

#print axioms master_match
end E949.Prep.Code
