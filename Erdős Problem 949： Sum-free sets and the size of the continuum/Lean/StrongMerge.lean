import StrongMaster
import StrongDef
import StrongBad
import StrongMissing
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]


variable {κ : M} {Q : ForcingPoset M}
variable {G : Set M} (hG : IsGenericFilter (prodPoset (poset κ) Q) G) (τ : PName (prodPoset (poset κ) Q))

include hG in
theorem master_pair (master : StrongMaster κ Q)
    (d : M) (hd : d ∈ₘ succCardM (omegaM M))
    (available : ∀ p ∈ G, ∀ X, CardLeM X (omegaM M) →
      ∃ q, ple (prodPoset (poset κ) Q) q p ∧ Block (prodPoset (poset κ) Q) τ κ X q) :
    ∃ t ∈ G, BadPair (prodPoset (poset κ) Q) τ κ d t := by
  apply Classical.byContradiction
  intro h
  have avoid : ∀ p ∈ G, ¬ BadPair (prodPoset (poset κ) Q) τ κ d p := fun p hp bad => h ⟨p,hp,bad⟩
  obtain ⟨p,hp,none⟩ := avoid_below (prodPoset (poset κ) Q) hG (defBadPair (prodPoset (poset κ) Q) τ κ d) avoid
  obtain ⟨a,ha,dense⟩ := dense_below (prodPoset (poset κ) Q) hG (defBlock (prodPoset (poset κ) Q) τ κ) available
  obtain ⟨b,hb,bp,ba⟩ := hG.compat hp ha
  have anti : ∀ W X q, W ⊆ₘ X → Block (prodPoset (poset κ) Q) τ κ X q → Block (prodPoset (poset κ) Q) τ κ W q := by
    rintro W X q sub ⟨i,B,hi,hB,ne,v,out,ch⟩
    exact ⟨i,B,hi,hB,ne,v,fun x hx hw => out x hx (sub x hw),ch⟩
  obtain ⟨u,X,ub,small,reflect⟩ := master d hd _ (defBlock (prodPoset (poset κ) Q) τ κ) anti b (hG.sub_P b hb)
  obtain ⟨q,qu,hq⟩ := dense u (ple_trans (prodPoset (poset κ) Q) ub ba) X small
  obtain ⟨s,W,t,hs,tq,ts,cross⟩ := reflect q qu hq
  obtain ⟨i,B,hi,hB,bne,bv,bout,bi⟩ := hq
  obtain ⟨j,C,hj,hC,cne,cv,cout,cj⟩ := hs
  exact none t (ple_trans (prodPoset (poset κ) Q) tq (ple_trans (prodPoset (poset κ) Q) qu (ple_trans (prodPoset (poset κ) Q) ub bp)))
    ⟨i,B,j,C,hi,hj,hB,hC,bne,cne,forcesMem_le (prodPoset (poset κ) Q) tq bi,forcesMem_le (prodPoset (poset κ) Q) ts cj,
      fun x hx y hy => cross x (bv x hx) (bout x hx) y (cv y hy) (cout y hy)⟩


#print axioms master_pair
end E949.Prep.Code
