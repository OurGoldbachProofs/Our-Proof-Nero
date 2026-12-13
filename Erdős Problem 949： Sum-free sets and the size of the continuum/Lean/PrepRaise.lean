import PrepMorassCompat
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem raise_top_exact {κ p x : M} {a : Approx M (Level M)}
    (vp : Valid κ p) (hp : Represents κ p a) (hx : x ∈ₘ κ)
    (out : ¬ x ∈ₘ fstM (topCode p)) (δ : Level M) :
    ∃ (q : M) (b : Approx M (Level M)), Valid κ q ∧ Represents κ q b ∧
      Stronger q p ∧ b.Extends a ∧ b.mat = a.mat ∧
      b.nodes = insert b.top a.nodes ∧ b.top.1 = insert x a.top.1 ∧
      a.top.2 < b.top.2 ∧ δ < b.top.2 ∧
      fstM (topCode q) = insertM x (fstM (topCode p)) ∧
      δ.val ∈ₘ sndM (topCode q) := by
  obtain ⟨u,hu⟩ := exists_gt (max a.top.2 δ)
  have up : a.top.2 < u := (le_max_left _ _).trans_lt hu
  have high : δ < u := (le_max_right _ _).trans_lt hu
  let X := insertM x (fstM (topCode p))
  let t : Node M (Level M) := (insert x a.top.1,u)
  have outside : x ∉ a.top.1 := by rw [← hp.coords]; exact out
  have above : ∀ z ∈ a.nodes, z.1 ⊂ t.1 ∧ z.2 < t.2 := by
    intro z hz
    have sub := a.greatest.2 z hz
    exact ⟨⟨sub.trans (Set.subset_insert _ _),
      fun bad => outside (sub (bad (Set.mem_insert _ _)))⟩,
      (a.good.mono z hz _ a.greatest.1 sub).trans_lt up⟩
  obtain ⟨good,top,ext⟩ := a.good.cap t (bot_le.trans_lt up) above
  let b : Approx M (Level M) := {
    nodes := insert t a.nodes
    top := t
    mat := a.mat
    good := good
    greatest := top
    support := a.support.trans (Set.subset_insert _ _)
    active := a.active.trans ext.1
    low := fun i hi j hj ne => (a.low i hi j hj ne).trans up
    small := a.small.insert t
    count := a.count.insert x }
  have grow : b.Extends a := ⟨ext,Set.Subset.rfl,Set.Subset.rfl,fun _ _ _ _ _ => rfl⟩
  have sub : X ⊆ₘ κ := by
    intro i hi
    rcases mem_insertM.mp hi with rfl|hi
    · exact hx
    · exact hp.universeBound _ hi
  have add : ∀ v n : M, CardLeM n (omegaM M) → CardLeM (insertM v n) (omegaM M) := by
    intro v n hn
    have eq : insertM v n = pairM v v ∪ₘ n := by
      apply extM
      intro z
      simp only [mem_insertM,mem_unionM,mem_pairM,or_self]
    rw [eq]
    exact cardLeM_union (show IsInfCardinalM (omegaM M) from
      ⟨omegaM_isCardinal,fun _ h => h⟩) (CH.countable_singleton _) hn
  have bd : Bounded κ (insertM (opairM X u.val) (nodeCode p)) := by
    intro z hz
    rcases mem_insertM.mp hz with rfl|hz
    · exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr sub,u.property⟩
    · exact vp.parts.2.1 _ hz
  have ex : points X = insert x a.top.1 := by
    rw [← hp.coords]
    ext i
    exact mem_insertM
  have en : nodes (insertM (opairM X u.val) (nodeCode p)) = b.nodes := by
    rw [nodes_insert,ex,hp.nodesEq]
  obtain ⟨q,vq,hq⟩ := represent b bd (add _ _ hp.smallNodes) (add x _ hp.smallTop) en ex
  refine ⟨q,b,vq,hq,stronger_of_extends vp vq hp hq grow,grow,rfl,rfl,rfl,up,high,
    points_inj (hq.coords.trans ex.symm),?_⟩
  have ht : topCode q = opairM (fstM (topCode q)) u.val := hq.top
  rw [ht,sndM_opairM]
  exact high

theorem raise_top [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ p x : M} (vp : Valid κ p) (hx : x ∈ₘ κ) (out : ¬ x ∈ₘ fstM (topCode p))
    (δ : Level M) :
    ∃ q, Valid κ q ∧ Stronger q p ∧ x ∈ₘ fstM (topCode q) ∧ δ.val ∈ₘ sndM (topCode q) := by
  obtain ⟨a,hp⟩ := vp.rep wf
  obtain ⟨q,_,vq,_,strong,_,_,_,_,_,_,eq,high⟩ := raise_top_exact vp hp hx out δ
  exact ⟨q,vq,strong,by rw [eq]; exact mem_insertM.mpr (Or.inl rfl),high⟩

#print axioms raise_top_exact
#print axioms raise_top
end E949.Prep.Code
