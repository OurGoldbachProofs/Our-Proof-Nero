import PrepMasterEncode
import PrepMasterFair
import EncClosure
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem fin_def : DefFn1 M finSubM := by
  apply Def2.iff_of_equiv (R := fun x y => ∀ z : M, z ∈ₘ finSubM x ↔ z ∈ₘ y)
  · exact fun x y => ⟨extM,by rintro rfl z; rfl⟩
  · exact Def2.all_of_def3 ((Def3.of_def2_02 fin_subset_def.swap).iff
      (Def3.of_def2_12 Def2.mem.swap))

noncomputable def requests (X δ N : M) :=
  omegaM M ×ₘ (finSubM X ×ₘ (finSubM ((X ×ₘ X) ×ₘ δ) ×ₘ finSubM N))

noncomputable def atStage (p : M) :=
  requests (fstM (topCode p)) (sndM (topCode p)) (nodeCode p)

theorem atStage_def : DefFn1 M atStage := by
  have x := (defTop (M := M)).comp defFn1_fstM
  have r := (defTop (M := M)).comp defFn1_sndM
  have e := ((x.comp2 x defFn2_prodM).comp2 r defFn2_prodM).comp fin_def
  exact (DefFn1.const (omegaM M)).comp2 ((x.comp fin_def).comp2
    (e.comp2 (defNode.comp fin_def) defFn2_prodM) defFn2_prodM) defFn2_prodM

theorem stage_nonempty (p : M) : ∃ u, u ∈ₘ atStage p := by
  have e : ∀ X : M, emptyM M ∈ₘ finSubM X :=
    fun X => mem_finSubM.mpr ⟨fun i h => (notMem_emptyM i h).elim,isFiniteM_empty⟩
  exact ⟨_,opairM_mem_prodM.mpr ⟨mem_omegaM_zero,opairM_mem_prodM.mpr
    ⟨e _,opairM_mem_prodM.mpr ⟨e _,e _⟩⟩⟩⟩

theorem stage_count {κ p : M} (h : Valid κ p) : CardLeM (atStage p) (omegaM M) := by
  have w : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  obtain ⟨X,r,_,he⟩ := h.top_mem
  have sc := succCardM_spec (M := M) omegaM_isCardinal
  have hcard : cardM r.val ∈ₘ succCardM (omegaM M) := by
    rcases (ord_sub_iff (cardM_isCardinal _).1 r.ord).mp (cardM_sub_ord r.ord) with lt|eq
    · exact ord_mem_trans sc.1.1 lt r.property
    · rw [eq]; exact r.property
  have cr := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq r.val)))
    (cardLeM_of_subM (sc.2.2.2 _ hcard (cardM_isCardinal _)))
  have cx := h.2.1.2.2.2.2.2.1
  have cn := h.2.1.2.2.2.2.1
  unfold atStage requests
  rw [he,sndM_opairM]
  rw [← he]
  exact cardLeM_prod w (cardLeM_of_subM (subM_refl _)) (cardLeM_prod w
    (cardLeM_finSubM w cx) (cardLeM_prod w (cardLeM_finSubM w
      (cardLeM_prod w (cardLeM_prod w cx cx) cr)) (cardLeM_finSubM w cn)))

#print axioms stage_count
end E949.Prep.Code
