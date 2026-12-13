import Filtered949
import HistorySeedExternal
import Level949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Double
open E949.External
variable {M ι : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  (sys : System κ E I R size group root top branch mark height closed coarse fine)
  {rank : M → M → M} {cover : M → M → M → Prop}

include sys in
theorem cross_seed (K : Data ι (Level M)) (idx : ι → M)
    {P Q : Piece ι} {S : Finset ι} {x y : ι → ℚ} {ξ ζ : ι}
    {i j u v : M}
    (hi : i ∈ₘ I) (hj : j ∈ₘ I) (ij : i ∈ₘ j)
    (hu : u ∈ₘ group i) (hv : v ∈ₘ group j)
    (pcoords : ∀ a, a ∈ P.coords ↔ idx a ∈ₘ branch u)
    (qcoords : ∀ a, a ∈ Q.coords ↔ idx a ∈ₘ branch v)
    (scoords : ∀ a, a ∈ S ↔ idx a ∈ₘ R)
    (hgt : ∀ a, (K.ht a).val = height (idx a))
    (pair : ∀ a b, a ≠ b → rank (idx a) (idx b) ⊆ₘ (K.pair a b).val)
    (ge : ∀ a b, a ≠ b → K.ht a ≤ K.pair a b)
    (close : ∀ a b z, a ≠ b → cover (idx a) (idx b) (idx z) → z ∈ K.closure a b)
    (contained : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ z ∈ K.closure a b, idx z ∈ₘ closed R)
    (ma : idx ξ = mark (root i) u) (mb : idx ζ = mark (root j) v)
    (nx : x ξ ≠ 0) (ny : y ζ ≠ 0)
    (above : (Ranked.rank K.ht K.pair S).val ∈ₘ i)
    (hits : hitsRoot root branch R (Ranked.rank K.ht K.pair S).val rank i v)
    (strong : ∀ b, b ∈ₘ (branch v \ₘ R) → top j ⊆ₘ rank (mark (root i) u) b)
    (covered : ∀ z, z ∈ₘ R → cover (mark (root i) u) (mark (root j) v) z) :
    CrossSeed K P Q x y ξ ζ S ∧ Clear K P Q ∧ High K P Q := by
  have ne : i ≠ j := by
    rintro rfl
    exact mem_irreflM _ ij
  have delta : ∀ a, a ∈ P.coords ∩ Q.coords ↔ idx a ∈ₘ R := by
    intro a
    rw [← sys.cross i j hi hj ne u hu v hv,mem_interM]
    exact and_congr (pcoords a) (qcoords a)
  have ml := sys.marked i hi u hu
  have mr := sys.marked j hj v hv
  rw [← ma] at ml
  rw [← mb] at mr
  have lhs : ξ ∈ P.coords \ Q.coords := by
    have a := (pcoords ξ).mpr (mem_sdiffM.mp ml).1
    exact ⟨a,fun b => (mem_sdiffM.mp ml).2 (sys.rootSub i hi _ ((delta ξ).mp ⟨a,b⟩))⟩
  have rhs : ζ ∈ Q.coords \ P.coords := by
    have b := (qcoords ζ).mpr (mem_sdiffM.mp mr).1
    exact ⟨b,fun a => (mem_sdiffM.mp mr).2 (sys.rootSub j hj _ ((delta ζ).mp ⟨a,b⟩))⟩
  have leaf : ∀ a, idx a ∈ₘ (branch u \ₘ root i) → Ranked.rank K.ht K.pair S < K.ht a := by
    intro a ha
    apply (Level.lt_iff _ _).mpr
    have bound : i ∈ₘ (K.ht a).val := by rw [hgt]; exact sys.high i hi u hu _ ha
    exact (K.ht a).ordinal.1 _ bound _ above
  have later : ∀ b ∈ Q.coords \ P.coords, idx b ∈ₘ (branch v \ₘ R) := by
    intro b hb
    exact mem_sdiffM.mpr ⟨(qcoords b).mp hb.1,fun h => hb.2 ((delta b).mpr h).1⟩
  have root_mem : ∀ a ∈ P.coords ∩ Q.coords, a ∈ S :=
    fun a ha => (scoords a).mpr ((delta a).mp ha)
  refine ⟨⟨lhs,rhs,nx,ny,fun a ha => root_mem a ha,leaf ξ ml,?_,?_,?_⟩,?_,?_⟩
  · intro a ha
    have low : K.ht a ≤ (⟨top i,sys.topCountable i hi⟩ : Level M) := by
      apply (Level.le_iff _ _).mpr
      rw [hgt]
      exact sys.bounded i hi u hu _ ((pcoords a).mp ha)
    have upper : (⟨j,sys.indices _ hj⟩ : Level M) < K.ht ζ := by
      apply (Level.lt_iff _ _).mpr
      rw [hgt]
      exact sys.high j hj v hv _ mr
    exact lt_of_le_of_lt low (lt_trans (show (⟨top i,sys.topCountable i hi⟩ : Level M) <
      (⟨j,sys.indices _ hj⟩ : Level M) from sys.spaced i j hi hj ij) upper)
  · intro b hb a ha
    have neq : ξ ≠ b := fun e => lhs.2 (e.symm ▸ hb.1)
    apply (Level.le_iff _ _).mpr
    rw [hgt]
    have bound := strong _ (later b hb)
    rw [← ma] at bound
    exact subM_trans (sys.bounded j hj v hv _ ((qcoords a).mp ha))
      (subM_trans bound (pair ξ b neq))
  · intro a ha
    apply close ξ ζ a (fun e => lhs.2 (e.symm ▸ rhs.1))
    rw [ma,mb]
    exact covered _ ((delta a).mp ha)
  · intro a ha b hb neq z hz f
    have mem := contained a (root_mem a ha) b (root_mem b hb) neq z f
    apply (delta z).mpr
    rcases hz with hp|hq
    · exact sys.avoidsCommon i hi u hu _ (mem_interM.mpr ⟨(pcoords z).mp hp,mem⟩)
    · exact sys.avoidsCommon j hj v hv _ (mem_interM.mpr ⟨(qcoords z).mp hq,mem⟩)
  · intro a ha b hb z hz
    have root_le := (Finset.le_sup (f := K.ht) (root_mem z hz)).trans (show S.sup K.ht ≤ Ranked.rank K.ht K.pair S from le_sup_left)
    have neq : a ≠ b := fun e => ha.2 (e.symm ▸ hb.1)
    apply le_trans root_le
    by_cases m : idx a ∈ₘ root i
    · have out : ¬ idx a ∈ₘ R := fun h => ha.2 ((delta a).mpr h).2
      have high := hits _ (mem_sdiffM.mpr ⟨m,out⟩) _ (later b hb)
      exact le_of_lt ((Level.lt_iff _ _).mpr (pair a b neq _ high))
    · exact (leaf a (mem_sdiffM.mpr ⟨(pcoords a).mp ha.1,m⟩)).le.trans (ge a b neq)

#print axioms cross_seed
end E949.Double

