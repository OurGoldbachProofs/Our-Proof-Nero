import StrongMaster
import PrepFinite
import PrepMasterEncode

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ p B : M}

/-- Internal induction on the length of a prefix of an enumeration. No
    well-foundedness hypothesis on the ambient model is needed. -/
theorem cover_finite_vertices
    (single : ∀ {p i : M}, p ∈ₘ (poset κ).P → i ∈ₘ κ →
      ∃ q, ple (poset κ) q p ∧ Valid κ q ∧ i ∈ₘ vertCode q)
    (hp : p ∈ₘ (poset κ).P) (hB : B ∈ₘ finSubM κ) :
    ∃ q, ple (poset κ) q p ∧ B ⊆ₘ vertCode q := by
  by_cases ne : ∃ i : M, i ∈ₘ B
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨sub,n,hn,enum⟩ := mem_finSubM.mp hB
    obtain ⟨f,hf⟩ := cardEqM_symm enum
    obtain ⟨seed,leSeed,validSeed,_⟩ := single hp (sub i hi)
    have entries : Def2 M (fun q a => (f ⬝ₘ a) ∈ₘ vertCode q) :=
      (both_def Def2.mem (DefFn2.fix_left defFn2_appM f) defVert).swap
    have pred : Def1 M (fun m => ∃ q, ple (poset κ) q p ∧ Valid κ q ∧
        ∀ a : M, a ∈ₘ m → a ∈ₘ n → (f ⬝ₘ a) ∈ₘ vertCode q) :=
      Def1.ex_of_def2 ((Def2.of_def1_right (Def1.of_def2_right p (def2_ple (poset κ)))).and
        ((Def2.of_def1_right (valid_def κ)).and
          (Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp
            ((Def3.of_def1_2 (Def1.mem_const n)).imp (Def3.of_def2_12 entries))))))
    obtain ⟨q,le,_,cover⟩ := omegaM_ind pred
      ⟨seed,leSeed,validSeed,fun a ha => (notMem_emptyM a ha).elim⟩ (by
        intro m _ ih
        obtain ⟨u,leu,vu,hu⟩ := ih
        by_cases hm : m ∈ₘ n
        · obtain ⟨v,lev,vv,hv⟩ :=
            single (ple_mem_left _ leu) (sub _ (appM_mem hf.1.1 hm))
          have grow : vertCode u ⊆ₘ vertCode v :=
            ((ple_poset.mp lev).2.resolve_left vu.ne_empty).2.2.2.1
          refine ⟨v,ple_trans _ lev leu,vv,?_⟩
          intro a ha han
          rcases mem_succOrdM.mp ha with rfl|h
          · exact hv
          · exact grow _ (hu a h han)
        · refine ⟨u,leu,vu,?_⟩
          intro a ha han
          rcases mem_succOrdM.mp ha with rfl|h
          · exact (hm han).elim
          · exact hu a h han) n hn
    refine ⟨q,le,?_⟩
    intro a ha
    obtain ⟨j,hj,eq⟩ := hf.2 a ha
    exact eq ▸ cover j hj hj
  · exact ⟨p,ple_refl _ hp,fun i hi => (ne ⟨i,hi⟩).elim⟩

theorem strong_finite {Q : ForcingPoset M}
    (single : ∀ {p i : M}, p ∈ₘ (poset κ).P → i ∈ₘ κ →
      ∃ q, ple (poset κ) q p ∧ Valid κ q ∧ i ∈ₘ vertCode q)
    (hp : p ∈ₘ (prodPoset (poset κ) Q).P) (hB : B ∈ₘ finSubM κ) :
    ∃ q, ple (prodPoset (poset κ) Q) q p ∧ B ⊆ₘ vertCode (fstM q) := by
  change p ∈ₘ ((poset κ).P ×ₘ Q.P) at hp
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prodM.mp hp
  obtain ⟨w,le,cover⟩ := cover_finite_vertices single hu hB
  exact ⟨opairM w v,ple_prodPoset_iff.mpr ⟨le,ple_refl _ hv⟩,by rwa [fstM_opairM]⟩

#print axioms strong_finite
end E949.Prep.Code
