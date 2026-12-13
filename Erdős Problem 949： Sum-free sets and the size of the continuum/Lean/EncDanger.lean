import EncHullSites
import EncGoodLow
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Ranked
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def DangerM (V : M) (add : M → M → M) (had : DefFn2 M add) (a p j U : M) : Prop :=
  p ∈ₘ V ∧ j ∈ₘ fCoord a ∧ U ⊆ₘ V ∧ IsFiniteM U ∧
  j ∈ₘ domM p ∧ lowDom a (activeM U) j ∧
  (∃ u : M, u ∈ₘ U) ∧ (∀ u : M, u ∈ₘ U → add p u ∈ₘ fSpec a) ∧
  ¬ p ∈ₘ fSpec a ∧ ¬ add p p ∈ₘ fSpec a ∧
  touchesM add (fSpec a) (dyHullM V add had (insertM p U))

theorem def_DangerM {V a p j U : M → M} (add : M → M → M) (had : DefFn2 M add)
    (hv : DefFn1 M V) (ha : DefFn1 M a) (hp : DefFn1 M p) (hj : DefFn1 M j)
    (hu : DefFn1 M U) : Def1 M (fun t => DangerM (V t) add had (a t) (p t) (j t) (U t)) := by
  have hs := ha.comp def_fSpec
  have nonempty : Def1 M (fun t => ∃ u : M, u ∈ₘ U t) := by
    apply ex_def
    exact comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp hu)
  have plus : Def1 M (fun t => ∀ u : M, u ∈ₘ U t → add (p t) u ∈ₘ fSpec (a t)) := by
    apply all_def
    exact (comp₂ Def2.mem defFn1_sndM (defFn1_fstM.comp hu)).imp
      (comp₂ Def2.mem ((defFn1_fstM.comp hp).comp2 defFn1_sndM had) (defFn1_fstM.comp hs))
  unfold DangerM
  refine (comp₂ Def2.mem hp hv).and ?_
  refine (comp₂ Def2.mem hj (ha.comp def_fCoord)).and ?_
  refine (comp₂ def2_subM hu hv).and ?_
  refine (Def1.comp_fn hu def1_isFiniteM).and ?_
  refine (comp₂ Def2.mem hj (hp.comp defFn1_domM)).and ?_
  refine (comp₃ def_lowDom ha (hu.comp def_activeM) hj).and ?_
  refine nonempty.and (plus.and ?_)
  refine (comp₂ Def2.mem hp hs).not.and ?_
  refine (comp₂ Def2.mem (hp.comp2 hp had) hs).not.and ?_
  exact comp₂ (def_touchesM add had) hs
    (hv.comp2 (hp.comp2 hu defFn2_insertM) (defFn2_dyHullM add had))

#print axioms def_DangerM
end E949.Enc
