import HistoryInternalPair
import HistoryNoDanger

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.External E949.Restriction E949.Restriction.Padding
open scoped FirstOrder Classical

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  {ι α : Type} [LinearOrder α] [OrderBot α]
  {idx : ι → M} {ord : α → M} {K : Data ι α} {rank : M → M → M}
  {P : M → Piece ι} {v : M → ι → ℚ}

def decoded (idx : ι → M) (A : M) : Set ι := {a | idx a ∈ₘ A}

/-- The interpretation of the ground-model labels on a family of candidates.
No external cardinality assumption on the group or its indices is used. -/
structure ReadGroup (K : Data ι α) (idx : ι → M) (ord : α → M)
    (E : M) (branch height closed : M → M) (rank fine : M → M → M)
    (P : M → Piece ι) (v : M → ι → ℚ) : Prop where
  valid : ∀ x, x ∈ₘ E → Valid K (P x)
  support : ∀ x, x ∈ₘ E → Supported (P x).coords (v x)
  coord : ∀ x, x ∈ₘ E → ∀ a, a ∈ (P x).coords ↔ idx a ∈ₘ branch x
  ht : ∀ a, height (idx a) = ord (K.ht a)
  ordinal : ∀ a, IsOrdinalM (ord a)
  pair : ∀ a b, rank (idx a) (idx b) = ord (K.pair a b)
  le : ∀ a b, ord a ⊆ₘ ord b → a ≤ b
  lt : ∀ a b, ord a ∈ₘ ord b → a < b
  close : ∀ J, IsFiniteM J → ∀ a b, idx a ∈ₘ J → idx b ∈ₘ J → a ≠ b →
    ∀ c ∈ K.closure a b, idx c ∈ₘ closed J
  aligned : ∀ x y, x ∈ₘ E → y ∈ₘ E → ∀ J, IsFiniteM J →
    branch x ∩ₘ branch y = J → fine J x = fine J y →
    ∃ f send, Mirror K (P x) (P y) f send ∧
      (∀ a : ↥(P x).coords, K.ht a.val = K.ht (f a).val) ∧
      send (pull Subtype.val (v x)) = pull Subtype.val (v y)

variable (sys : System κ E I R size group root top branch mark height closed coarse fine)
    (read : ReadGroup K idx ord E branch height closed rank fine P v)
    {i x y : M}
include sys read

theorem read_inter (hi : i ∈ₘ I) (hx : x ∈ₘ group i) (hy : y ∈ₘ group i) (ne : x ≠ y) :
    (P x).coords ∩ (P y).coords = decoded idx (root i) := by
  ext a
  change a ∈ (P x).coords ∧ a ∈ (P y).coords ↔ idx a ∈ₘ root i
  rw [read.coord x (sys.sub i hi x hx),read.coord y (sys.sub i hi y hy),
    ← sys.delta i hi x y hx hy ne,mem_interM]

theorem read_clear (hi : i ∈ₘ I) (hx : x ∈ₘ group i) (hy : y ∈ₘ group i) (ne : x ≠ y) :
    Clear K (P x) (P y) := by
  unfold Clear
  rw [read_inter sys read hi hx hy ne]
  intro a ha b hb diff c hc hc'
  have member := read.close _ (sys.finiteRoot i hi) a b ha hb diff c hc'
  rcases hc with h|h
  · exact sys.avoids i hi x hx _ (mem_interM.mpr
      ⟨(read.coord x (sys.sub i hi x hx) c).mp h,member⟩)
  · exact sys.avoids i hi y hy _ (mem_interM.mpr
      ⟨(read.coord y (sys.sub i hi y hy) c).mp h,member⟩)

theorem read_tall (hi : i ∈ₘ I) (hx : x ∈ₘ group i) (hy : y ∈ₘ group i)
    (cross : CrossAbove (fun a b c => rank a b = c) (top i) (root i) (branch x) (branch y)) :
    Tall K (P x) (P y) := by
  have cx := read.coord x (sys.sub i hi x hx)
  have cy := read.coord y (sys.sub i hi y hy)
  intro a ha b hb k hk
  have ax := mem_sdiffM.mpr (show idx a ∈ₘ branch x ∧ ¬ idx a ∈ₘ root i from
    ⟨(cx a).mp ha.1,fun h => ha.2 ((cy a).mpr (sys.inBranch i hi y hy _ h))⟩)
  have by' := mem_sdiffM.mpr (show idx b ∈ₘ branch y ∧ ¬ idx b ∈ₘ root i from
    ⟨(cy b).mp hb.1,fun h => hb.2 ((cx b).mpr (sys.inBranch i hi x hx _ h))⟩)
  obtain ⟨c,hc,e,higher⟩ := cross _ ax _ by'
  have bound : height (idx k) ⊆ₘ top i :=
    hk.elim (fun h => sys.bounded i hi x hx _ ((cx k).mp h))
      (fun h => sys.bounded i hi y hy _ ((cy k).mp h))
  have oc := isOrdinalM_mem (succCardM_spec (omegaM_isCardinal (M := M))).1.1 hc
  apply read.le
  rw [← read.ht,← read.pair,e]
  exact subM_trans bound (oc.1 _ higher)

theorem read_leaf (hi : i ∈ₘ I) (hx : x ∈ₘ group i) {D : Finset ι}
    (low : ord (E949.Ranked.rank K.ht K.pair D) ∈ₘ i) :
    ∀ a ∈ (P x).coords \ decoded idx (root i), E949.Ranked.rank K.ht K.pair D < K.ht a := by
  intro a ha
  have h := sys.high i hi x hx _ (mem_sdiffM.mpr
    ⟨(read.coord x (sys.sub i hi x hx) a).mp ha.1,ha.2⟩)
  apply read.lt
  rw [← read.ht]
  have ho := read.ordinal (K.ht a)
  rw [← read.ht] at ho

  exact ho.1 _ h _ low



#print axioms read_tall
end E949.Double
