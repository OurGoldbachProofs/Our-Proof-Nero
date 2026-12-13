import DoubleTable
import DoubleTags
import DoublePositions
import EncColorRoot

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable section

variable {f enum : M → M} (hf : DefFn1 M f) (he : DefFn1 M enum)
    {R T : M → M → M → Prop} (hr : Def3 M R) (ht : Def3 M T)
    {mark : M → M → M} (hm : DefFn2 M mark)
    {rank : M → M → M} {height : M → M} (hk : DefFn2 M rank) (hh : DefFn1 M height)
    (maximum : M → M)

def coarse (Q A r x : M) :=
  opairM (paint he hr ht Q A (f x))
    (opairM (positions (hf.comp length_fn) (hf.comp he) hm r x)
      (pullVec (length (f x)) (enum (f x)) Q x))

def fine (Q r x : M) :=
  opairM (coarse hf he hr ht hm Q r r x)
    (opairM (exactTable hk hh (length (f x)) (enum (f x))) (maximum x))

def typePalette (Q L A : M) :=
  palette A L ×ₘ (positionPalette M ×ₘ finSubM (omegaM M ×ₘ Q))

def exactPalette (Q L r : M) :=
  typePalette Q L r ×ₘ (tablePalette M ×ₘ succCardM (omegaM M))

theorem typeBound {Q L : M} (hq : CardLeM Q (omegaM M)) (hl : CardLeM L (omegaM M))
    (A : M) (fa : IsFiniteM A) : CardLeM (typePalette Q L A) (omegaM M) := by
  have o : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
  exact cardLeM_prod o (palette_small fa hl)
    (cardLeM_prod o (positionPalette_bound M) (tag_count hq))

theorem exactBound {Q L : M} (hq : CardLeM Q (omegaM M)) (hl : CardLeM L (omegaM M))
    (r : M) (fr : IsFiniteM r) : CardLeM (exactPalette Q L r) (succCardM (omegaM M)) := by
  have s := succCardM_spec (M := M) omegaM_isCardinal
  have o : IsInfCardinalM (succCardM (omegaM M)) := ⟨s.1,s.1.1.1 _ s.2.2.1⟩
  exact cardLeM_prod o (cardLeM_trans (typeBound hq hl r fr) (cardLeM_of_subM o.2))
    (cardLeM_prod o (tablePalette_bound M) (cardLeM_refl _))

theorem defCoarse (Q A : M) : DefFn2 M (coarse hf he hr ht hm Q A) := by
  apply fn₂
  have x := defFn1_sndM (M := M)
  exact ((x.comp hf).comp (paint_def he hr ht Q A)).comp2
    ((defFn1_fstM.comp2 x (positions_def (hf.comp length_fn) (hf.comp he) hm)).comp2
      (x.comp (tag_def (hf.comp length_fn) (hf.comp he) Q)) defFn2_opairM) defFn2_opairM

theorem defFine (hmax : DefFn1 M maximum) (Q : M) :
    DefFn2 M (fine hf he hr ht hm hk hh maximum Q) := by
  apply fn₂
  have x := defFn1_sndM (M := M)
  have r := defFn1_fstM (M := M)
  exact ((r.comp2 (x.comp hf) (paint_def2 he hr ht Q)).comp2
    ((r.comp2 x (positions_def (hf.comp length_fn) (hf.comp he) hm)).comp2
      (x.comp (tag_def (hf.comp length_fn) (hf.comp he) Q)) defFn2_opairM) defFn2_opairM).comp2
    ((x.comp (def_exactTable hk hh (hf.comp length_fn) (hf.comp he))).comp2
      (x.comp hmax) defFn2_opairM) defFn2_opairM

theorem typeMap {Q L A r x : M} (fa : IsFiniteM A) (fp : IsFiniteM (fstM (f x)))
    (bij : IsBijM (enum (f x)) (length (f x)) (fstM (f x)))
    (hx : x ∈ₘ finSubM (fstM (f x) ×ₘ Q))
    (hl : pullSpec (length (f x)) (enum (f x)) Q (sndM (f x)) ∈ₘ L) :
    coarse hf he hr ht hm Q A r x ∈ₘ typePalette Q L A := by
  have hn : length (f x) ∈ₘ omegaM M := isFiniteM_iff_cardM_mem_omegaM.mp fp
  exact opairM_mem_prodM.mpr ⟨paint_mem he hr ht fa fp hl, opairM_mem_prodM.mpr
    ⟨positions_mem (hf.comp length_fn) (hf.comp he) hm r (x := x) hn,tag_mem hn bij hx⟩⟩

theorem exactMap {Q L r x : M} (fr : IsFiniteM r) (fp : IsFiniteM (fstM (f x)))
    (bij : IsBijM (enum (f x)) (length (f x)) (fstM (f x)))
    (hx : x ∈ₘ finSubM (fstM (f x) ×ₘ Q))
    (hl : pullSpec (length (f x)) (enum (f x)) Q (sndM (f x)) ∈ₘ L)
    (hH : ∀ i, i ∈ₘ length (f x) → height (enum (f x) ⬝ₘ i) ∈ₘ succCardM (omegaM M))
    (hR : ∀ i j, i ∈ₘ length (f x) → j ∈ₘ length (f x) →
      rank (enum (f x) ⬝ₘ i) (enum (f x) ⬝ₘ j) ∈ₘ succCardM (omegaM M))
    (hmx : maximum x ∈ₘ succCardM (omegaM M)) :
    fine hf he hr ht hm hk hh maximum Q r x ∈ₘ exactPalette Q L r :=
  opairM_mem_prodM.mpr ⟨typeMap hf he hr ht hm fr fp bij hx hl,opairM_mem_prodM.mpr
    ⟨table_mem hk hh (n := length (f x)) (e := enum (f x))
      (isFiniteM_iff_cardM_mem_omegaM.mp fp) hH hR,hmx⟩⟩

theorem same {Q r x y : M} (eq : fine hf he hr ht hm hk hh maximum Q r x =
    fine hf he hr ht hm hk hh maximum Q r y) :
    maximum x = maximum y ∧ ∀ A, A ⊆ₘ r →
      coarse hf he hr ht hm Q A r x = coarse hf he hr ht hm Q A r y := by
  obtain ⟨c,d⟩ := opairM_inj eq
  obtain ⟨p,t⟩ := opairM_inj c
  refine ⟨(opairM_inj d).2,?_⟩
  intro A ha
  exact congrArg₂ opairM (paint_subset he hr ht ha p) t

#print axioms defFine
#print axioms defCoarse
#print axioms exactBound
#print axioms typeBound
#print axioms exactMap
#print axioms typeMap
#print axioms same
end
end E949.Double
