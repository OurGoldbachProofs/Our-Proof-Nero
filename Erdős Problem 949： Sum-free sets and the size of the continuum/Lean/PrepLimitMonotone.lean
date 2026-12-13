import PrepMasterLimitSpec
import PrepMorassParts
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

open E949.Enc

private theorem increasing {f : M → M} (d : DefFn1 M f)
    (step : ∀ i, i ∈ₘ omegaM M → f i ⊆ₘ f (succOrdM i))
    {i n : M} (hi : i ∈ₘ omegaM M) (hn : n ∈ₘ omegaM M) (le : i ⊆ₘ n) :
    f i ⊆ₘ f n := by
  have pred : Def1 M (fun m => ∀ k, k ∈ₘ m → f k ⊆ₘ f m) :=
    all_def ((comp₂ Def2.mem defFn1_sndM defFn1_fstM).imp
      (comp₂ def2_subM (defFn1_sndM.comp d) (defFn1_fstM.comp d)))
  have h := omegaM_ind pred (fun k hk => (notMem_emptyM k hk).elim)
    (fun m hm ih k hk => by
      rcases mem_succOrdM.mp hk with rfl|h
      · exact step _ hm
      · exact fun z hz => step m hm z (ih k h z hz))
  rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hi)
      (isOrdinalM_mem omegaM_isOrdinal hn)).mp le with lt|rfl
  · exact h n hn i lt
  · exact fun _ x => x

theorem LimitSpec.monotone {κ F b : M} {Q : ForcingPoset M} (_s : LimitSpec κ F b)
    (valid : ∀ n, n ∈ₘ omegaM M → Valid κ (fstM (F ⬝ₘ n)))
    (g : ∀ n, n ∈ₘ omegaM M → grows Q (F ⬝ₘ n) (F ⬝ₘ succOrdM n)) :
    ∀ i, i ∈ₘ omegaM M → ∀ n, n ∈ₘ omegaM M → i ⊆ₘ n →
      family (F ⬝ₘ i) ⊆ₘ family (F ⬝ₘ n) ∧ topSet (F ⬝ₘ i) ⊆ₘ topSet (F ⬝ₘ n) ∧
      height (F ⬝ₘ i) ⊆ₘ height (F ⬝ₘ n) := by
  have d := DefFn2.fix_left defFn2_appM F
  have dt : DefFn1 M topSet := (defFn1_fstM.comp defTop).comp defFn1_fstM
  have dr : DefFn1 M height := (defFn1_fstM.comp defTop).comp defFn1_sndM
  have dn : DefFn1 M family := defFn1_fstM.comp defNode
  intro i hi n hn le
  refine ⟨increasing (d.comp dn) (fun k hk => (g k hk).2.1) hi hn le,
    increasing (d.comp dt) (fun k hk => (g k hk).2.2.1) hi hn le,
    increasing (d.comp dr) ?_ hi hn le⟩
  intro k hk
  have ho : IsOrdinalM (height (F ⬝ₘ succOrdM k)) := by
    obtain ⟨X,r,_,e⟩ := (valid _ (mem_omegaM_succ hk)).top_mem
    unfold height
    rw [e,sndM_opairM]
    exact r.ord
  exact ho.1 _ (g k hk).2.2.2.2.1

#print axioms LimitSpec.monotone
end E949.Prep.Code
