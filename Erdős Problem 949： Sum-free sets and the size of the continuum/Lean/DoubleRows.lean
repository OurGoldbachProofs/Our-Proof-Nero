import DoubleInput
import DoubleLambda
import DoubleDef
import DoubleChoice
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ E : M} {branch : M → M} {mark : M → M → M}
    {height closed : M → M} {coarse : M → M → M → M} {fine : M → M → M}
    {Q : M} {b low maximum exactPalette typePalette : M → M}
    (h : Input κ E branch mark height closed coarse fine Q b low maximum exactPalette typePalette)
include h

theorem Input.rows :
    ∃ size group root rep : M → M, DefFn1 M size ∧ DefFn1 M group ∧
      DefFn1 M root ∧ DefFn1 M rep ∧ ∀ i, i ∈ₘ succCardM (omegaM M) →
      (IsRegularCardM (size i) ∧ succCardM (omegaM M) ∈ₘ size i ∧
        b i ∈ₘ size i ∧ size i ∈ₘ κ) ∧
      group i ⊆ₘ E ∧ CardEqM (group i) (size i) ∧ root i ∈ₘ finSubM κ ∧
      rep i ∈ₘ group i ∧ Row branch closed low fine mark i (root i) (rep i) (group i) := by
  obtain ⟨size,hs,prop⟩ := lambdas h.card h.unc h.lim h.defB h.defLow h.hB h.small
  have each : ∀ i, i ∈ₘ succCardM (omegaM M) →
      ∃ J r x : M, J ⊆ₘ E ∧ CardEqM J (size i) ∧ r ∈ₘ finSubM κ ∧
        x ∈ₘ J ∧ Row branch closed low fine mark i r x J := by
    intro i hi
    obtain ⟨reg,large,_,below,small⟩ := prop i hi
    have unc : omegaM M ∈ₘ size i :=
      reg.1.1.1.1 _ large _ (succCardM_spec omegaM_isCardinal).2.2.1
    obtain ⟨A,sub,sz⟩ := extract h.card h.hE below
    obtain ⟨J,r,c,sj,eq,fin,_,delta,part⟩ :=
      LargeDelta.vector_group reg unc sz h.defBranch
        (fun x hx => h.finite x (sub _ hx)) h.count (v := fun x => x) Def2.eq
        (fun _ _ _ _ e => e) (fun x hx => h.graph x (sub _ hx))
        (fun r => low i ∪ₘ closed r) exactPalette fine
        (fun r fr => LargeDelta.small_binary_union reg unc small
          (fun le => not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans le (h.cc r fr))))
        (fun r fr le => not_cardLeM_of_ord_lt reg.1.1 large
          (cardLeM_trans le (h.exactBound r fr)))
        (fun r _ => DefFn2.fix_left h.defFine r)
        (fun r fr x hx ss priv _ => h.exactMap r fr x (sub _ hx) ss
          (h.markSpec r x (sub _ hx) ss priv).1)
    obtain ⟨e,he⟩ := cardEqM_symm eq
    have hx := appM_mem he.1.1 unc
    have incl := subM_trans sj sub
    refine ⟨J,r,_,incl,eq,mem_finSubM.mpr
      ⟨subM_trans (part _ hx).1 (h.bounded _ (incl _ hx)),fin⟩,hx,delta,?_⟩
    intro u hu
    obtain ⟨ss,priv,avoid,col⟩ := part u hu
    obtain ⟨m,nz⟩ := h.markSpec r u (incl _ hu) ss priv
    exact ⟨ss,m,avoid,col.trans (part _ hx).2.2.2.symm,mem_domM.mpr nz⟩
  obtain ⟨group,root,rep,hg,hr,hp,spec⟩ :=
    choose_groups hs (P := Row branch closed low fine mark)
      (row_def h.defBranch h.defClosed h.defLow h.defFine h.defMark) each
  refine ⟨size,group,root,rep,hs,hg,hr,hp,?_⟩
  intro i hi
  obtain ⟨reg,large,bi,below,_⟩ := prop i hi
  exact ⟨⟨reg,large,bi,below⟩,spec i hi⟩

#print axioms Input.rows
end E949.Double
