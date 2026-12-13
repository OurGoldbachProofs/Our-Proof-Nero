import DoubleRows
import DoubleClean
import DoubleSpace
import DoubleThreshold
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

set_option maxHeartbeats 1800000 in
theorem Input.system (threshold χ : M → M)
    (ht : ∀ R, R ∈ₘ finSubM κ → threshold R ∈ₘ succCardM (omegaM M))
    (hc : ∀ R, R ∈ₘ finSubM κ → χ R ∈ₘ κ) :
    ∃ I R : M, ∃ size group root top : M → M,
      System κ E I R size group root top branch mark height closed coarse fine ∧
      ∀ i, i ∈ₘ I → threshold R ∈ₘ i ∧ χ R ∈ₘ size i := by
  obtain ⟨size,group,root,rep,hs,hg,hr,hp,rows⟩ := h.rows
  have reg := succCardM_isRegular (show IsInfCardinalM (omegaM M) from
    ⟨omegaM_isCardinal,subM_refl _⟩)
  have unc := (succCardM_spec (M := M) omegaM_isCardinal).2.2.1
  have fin := fun i hi => (mem_finSubM.mp (rows i hi).2.2.2.1).2
  have sub := fun i hi => (rows i hi).2.1
  have row := fun i hi => (rows i hi).2.2.2.2.2
  have rp := fun i hi => (rows i hi).2.2.2.2.1
  have inE := fun i hi => sub i hi _ (rp i hi)
  have elem := fun i hi => (row i hi).2 _ (rp i hi)
  obtain ⟨A,R,c,sa,eq,fr,_,delta,part⟩ :=
    LargeDelta.group reg unc (cardEqM_refl _) hr fin (fun _ => omegaM M)
      closed typePalette (fun R i => coarse R (root i) (rep i))
      (fun _ _ => not_cardLeM_of_ord_lt reg.1.1 unc)
      (fun r f le => not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans le (h.cc r f)))
      (fun r f le => not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans le (h.typeBound r f)))
      (fun r f => hr.comp2 hp (h.defCoarse r f))
      (fun r f i hi si _ _ => h.typeMap r _ _ f (inE i hi) si (elem i hi).1 (elem i hi).2.1)
  have fR : R ∈ₘ finSubM κ := by
    obtain ⟨e,he⟩ := cardEqM_symm eq
    have ha := appM_mem he.1.1 unc
    exact mem_finSubM.mpr ⟨subM_trans (part _ ha).1
      (mem_finSubM.mp (rows _ (sa _ ha)).2.2.2.1).1,fr⟩
  obtain ⟨d,hd,bound⟩ := threshold_bound h.tail (ht R fR) (hc R fR)
  have topD := hp.comp h.defMax
  obtain ⟨I,si,many,init,space⟩ := spaced sa eq topD
    (fun i hi => h.maxOrd _ (inE i (sa _ hi))) hd
  have idx := subM_trans si sa
  have sizes := fun i hi => (rows i (idx _ hi)).1
  have rowI := fun i hi => row i (idx _ hi)
  obtain ⟨clean,dc,props⟩ := clean_groups hs hg hr h.defBranch idx
    (fun i hi => (sizes i hi).1) (fun i hi => (sizes i hi).2.1)
    (fun i hi => (rows i (idx _ hi)).2.2.1) (fun i hi => fin i (idx _ hi))
    (fun i hi => (rowI i hi).1)
  have avoid := clean_petals hr (fun i hi => (props i hi).2.2)
  have members := fun i hi => subM_trans (props i hi).1 (sub i (idx _ hi))
  have pts := fun i hi x hx => (rowI i hi).2 x ((props i hi).1 x hx)
  have same := fun i hi x hx => h.same _ x _ (members i hi x hx) (inE i (idx _ hi))
    (pts i hi x hx).1 (elem i (idx _ hi)).1 (pts i hi x hx).2.1 (elem i (idx _ hi)).2.1
    (pts i hi x hx).2.2.2.1
  have upper : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ clean i → ∀ a, a ∈ₘ branch x →
      height a ⊆ₘ maximum (rep i) := by
    intro i hi x hx a ha
    rw [← (same i hi x hx).1]
    exact h.maxLe x (members i hi _ hx) a ha
  have high : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ clean i → ∀ a, a ∈ₘ (branch x \ₘ root i) →
      i ∈ₘ height a := by
    intro i hi x hx a ha
    obtain ⟨mem,notin⟩ := mem_sdiffM.mp ha
    exact h.high i (idx _ hi) a (h.bounded x (members i hi _ hx) a mem)
      (fun bad => notin ((pts i hi x hx).2.2.1 _ (mem_interM.mpr
        ⟨mem,mem_unionM.mpr (.inl bad)⟩)))
  have avoids : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ clean i → (branch x ∩ₘ closed (root i)) ⊆ₘ root i := by
    intro i hi x hx a ha
    obtain ⟨mem,cx⟩ := mem_interM.mp ha
    exact (pts i hi x hx).2.2.1 _ (mem_interM.mpr ⟨mem,mem_unionM.mpr (.inr cx)⟩)
  have partI := fun i hi => part i (si _ hi)
  have co : ∀ i, i ∈ₘ I → ∀ x, x ∈ₘ clean i → coarse R (root i) x = c :=
    fun i hi x hx => ((same i hi x hx).2 R (partI i hi).1).trans (partI i hi).2.2.2
  have ord := fun i hi => isOrdinalM_mem reg.1.1.1 (idx i hi)
  have dis : ∀ i j, i ∈ₘ I → j ∈ₘ I → i ∈ₘ j → ∀ x, x ∈ₘ clean i →
      ∀ y, y ∈ₘ clean j → ∀ a, a ∈ₘ (branch x \ₘ root i) → ¬ a ∈ₘ (branch y \ₘ root j) := by
    intro i j hi hj lt x hx y hy a ha hb
    exact mem_irreflM j ((ord j hj).1 _ (space i hi j hj lt) _
      (upper i hi x hx a (mem_sdiffM.mp ha).1 _ (high j hj y hy a hb)))
  refine ⟨I,R,size,clean,root,_,⟨hs,dc,hr,topD,h.defBranch,h.defMark,h.defHeight,
    h.defClosed,h.defFine,h.defCoarse R fr,idx,many,fr,fun i hi => (sizes i hi).1,
    fun i hi => (sizes i hi).2.1,fun i hi => (sizes i hi).2.2.2,members,
    fun i hi => (props i hi).2.1,fun i hi => fin i (idx _ hi),fun i hi => (partI i hi).1,
    fun i j hi hj => delta i j (si _ hi) (si _ hj),fun i hi => (partI i hi).2.2.1,
    fun i hi => h.maxOrd _ (inE i (idx _ hi)),fun i j hi hj => space i hi j hj,
    fun i hi x hx => h.finite x (members i hi _ hx),
    fun i hi x hx => h.bounded x (members i hi _ hx),
    fun i hi x hx => (pts i hi x hx).1,
    fun i hi x y hx hy => (rowI i hi).1 x y ((props i hi).1 _ hx) ((props i hi).1 _ hy),
    fun i hi x hx => (pts i hi x hx).2.1,fun i hi x hx => mem_domM.mp (pts i hi x hx).2.2.2.2,
    high,upper,avoids,?_,avoid,?_,
    fun i hi x y hx hy => (pts i hi x hx).2.2.2.1.trans (pts i hi y hy).2.2.2.1.symm,
    fun i j hi hj x hx y hy => (co i hi x hx).trans (co j hj y hy).symm⟩,?_⟩
  · intro i hi x hx a ha
    obtain ⟨mem,cx⟩ := mem_interM.mp ha
    exact (partI i hi).2.2.1 _ (mem_interM.mpr ⟨avoids i hi x hx _
      (mem_interM.mpr ⟨mem,h.mono _ _ (partI i hi).1 _ cx⟩),cx⟩)
  · intro i j hi hj ne x hx y hy
    apply two_meet (delta i j (si _ hi) (si _ hj) ne) (pts i hi x hx).1 (pts j hj y hy).1
      (avoid i j hi hj x hx) (avoid j i hj hi y hy)
    rcases ord_trichotomy (ord i hi) (ord j hj) with lt | eq | gt
    · exact dis i j hi hj lt x hx y hy
    · exact (ne eq).elim
    · exact fun a ha hb => dis j i hj hi gt y hy x hx a hb ha
  · intro i hi
    obtain ⟨ht',le⟩ := bound i (idx i hi) (init i hi)
    refine ⟨ht',?_⟩
    have hbi := (sizes i hi).2.2.1
    have os := (sizes i hi).1.1.1.1
    rcases ord_trichotomy (isOrdinalM_mem h.card.1 (hc R fR)) (isOrdinalM_mem os hbi) with lt|e|gt
    · exact os.1 _ hbi _ lt
    · rwa [e]
    · exact (mem_irreflM _ (le _ gt)).elim

#print axioms Input.system
end E949.Double
