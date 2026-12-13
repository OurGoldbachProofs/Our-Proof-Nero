import PrepMasterEncode
import PrepMasterSucc
import PrepMorassExtended
import PrepMorassRepresent
import PrepMorassRealize
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem twin_compat {κ p q : M} (vp : Valid κ p) (vq : Valid κ q)
    {a b : Approx M (Level M)} (hp : Represents κ p a) (hq : Represents κ q b)
    {f g : M → M} (h : Approx.Twin a b f) (k : Approx.Twin b a g)
    (ab : ¬ a.top.1 ⊆ b.top.1) (ba : ¬ b.top.1 ⊆ a.top.1) :
    Forcing.compat (poset κ) p q := by
  obtain ⟨u,hu⟩ := exists_gt (max a.top.2 b.top.2)
  obtain ⟨r,rp,rq,nodesEq,topEq⟩ := h.extended k ab ba u
    ((le_max_left _ _).trans_lt hu) ((le_max_right _ _).trans_lt hu)
  let X := fstM (topCode p) ∪ₘ fstM (topCode q)
  let n := nodeCode p ∪ₘ nodeCode q
  let t := opairM X u.val
  have sub : X ⊆ₘ κ := by
    intro i hi
    exact (mem_unionM.mp hi).elim (hp.universeBound i) (hq.universeBound i)
  have bd : Bounded κ (insertM t n) := by
    intro z hz
    rcases mem_insertM.mp hz with rfl|hz
    · exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr sub,u.property⟩
    · exact (mem_unionM.mp hz).elim (vp.parts.2.1 _) (vq.parts.2.1 _)
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, fun _ x => x⟩
  have ct := cardLeM_union inf hp.smallTop hq.smallTop
  have cn : CardLeM (insertM t n) (omegaM M) := by
    have eq : insertM t n = pairM t t ∪ₘ n := by
      apply extM
      intro z
      simp only [mem_insertM,mem_unionM,mem_pairM,or_self]
    rw [eq]
    exact cardLeM_union inf (CH.countable_singleton _) (cardLeM_union inf hp.smallNodes hq.smallNodes)
  have ex : points X = a.top.1 ∪ b.top.1 := by rw [← hp.coords,← hq.coords]; exact points_union _ _
  have en : nodes (insertM t n) = r.nodes := by
    unfold t n
    rw [nodes_insert,nodes_union,ex,hp.nodesEq,hq.nodesEq,nodesEq]
  obtain ⟨w,vw,hw⟩ := represent r bd cn ct en (by rw [topEq]; exact ex)
  exact ⟨w,mem_insertM.mpr (Or.inr (mem_conditions.mpr vw)),
    (ple_iff_extends vp vw hp hw).mpr rp,(ple_iff_extends vq vw hq hw).mpr rq⟩
#print axioms twin_compat
end E949.Prep.Code
