import PrepMasterEncode
import PrepMorassRepresent
import PrepMorassRealize

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep

namespace Approx
variable {ι α : Type} [LinearOrder α] [OrderBot α]
    {q s : Approx ι α} {X : Set ι} {ζ c : α}

/-- Merge the reflected finite matrix while retaining the entire outer
family of nodes.  The top bound is checked even if it is not active. -/
theorem merge_reflected (active : (X,ζ) ∈ q.mat.side)
    (ext : EndExtension s.nodes q.nodes) (h : Matrix.Reflects q.mat s.mat X ζ)
    (hc : c < ζ) :
    ∃ u : Approx ι α, u.nodes = q.nodes ∧ u.top = q.top ∧ u.Extends q ∧ u.Extends s ∧
      ∀ i ∈ q.mat.verts, i ∉ X → ∀ j ∈ s.mat.verts, j ∉ q.mat.verts → u.mat.col i j = c := by
  have sub : X ⊆ q.top.1 := q.greatest.2 _ (q.active active)
  have le : ζ ≤ q.top.2 := q.good.mono _ (q.active active) _ q.greatest.1 sub
  let m : Matrix ι α :=
    ⟨_,_,Matrix.merged q.mat s.mat c,q.mat.finiteV.union s.mat.finiteV,
      q.mat.finiteS.union s.mat.finiteS,Matrix.merged_symm q.mat s.mat c,h.valid hc⟩
  have low : ∀ i ∈ m.verts, ∀ j ∈ m.verts, i ≠ j → m.col i j < q.top.2 := by
    intro i _ j _ ne
    change Matrix.merged q.mat s.mat c i j < q.top.2
    unfold Matrix.merged
    split
    · next b => exact q.low _ b.1 _ b.2 ne
    · split
      · next b => exact (h.small _ b.1 _ b.2 ne).trans_le le
      · exact hc.trans_le le
  let u : Approx ι α := ⟨q.nodes,q.top,m,q.good,q.greatest,
    Set.union_subset q.support (h.inside.trans sub),
    Set.union_subset q.active (s.active.trans ext.1),low,q.small,q.count⟩
  refine ⟨u,rfl,rfl,⟨⟨Set.Subset.rfl,fun _ hy _ _ _ => hy⟩,
    Set.subset_union_left,Set.subset_union_left,?_⟩,
    ⟨ext,Set.subset_union_right,Set.subset_union_right,?_⟩,?_⟩
  · intro i hi j hj _
    exact ite_eq_left ⟨hi,hj⟩
  · intro i hi j hj ne
    exact h.right c hi hj ne
  · intro i _ hi j _ hj
    have his : i ∉ s.mat.verts := fun e => hi (h.inside e)
    change Matrix.merged q.mat s.mat c i j = c
    simp [Matrix.merged,his,hj]
end Approx

namespace Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem master_compat [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ q s X : M} {ζ c : Level M} (vq : Valid κ q) (vs : Valid κ s)
    (active : opairM X ζ.val ∈ₘ sideCode q)
    (nodes : nodeCode s ⊆ₘ nodeCode q)
    (back : ∀ y, y ∈ₘ nodeCode q → fstM y ⊆ₘ fstM (topCode s) → y ∈ₘ nodeCode s)
    (inside : fstM (topCode s) ⊆ₘ X)
    (lt : sndM (topCode s) ∈ₘ ζ.val)
    (trace : ∀ i, i ∈ₘ vertCode q → i ∈ₘ X → i ∈ₘ vertCode s)
    (agree : ∀ i j d, i ∈ₘ X → j ∈ₘ X → opairM (opairM i j) d ∈ₘ edgeCode q →
      opairM (opairM i j) d ∈ₘ edgeCode s)
    (avoid : ∀ y, y ∈ₘ sideCode q → sndM y ∈ₘ ζ.val → ∀ i, i ∈ₘ vertCode s →
      i ∈ₘ fstM y → i ∈ₘ vertCode q)
    (hc : c < ζ) :
    ∃ u, Valid κ u ∧ ple (poset κ) u q ∧ ple (poset κ) u s ∧
      ∀ i, i ∈ₘ vertCode q → ¬ i ∈ₘ X → ∀ j, j ∈ₘ vertCode s →
        ¬ j ∈ₘ vertCode q → coloured u i j c := by
  obtain ⟨a,ha⟩ := vq.rep wf
  obtain ⟨b,hb⟩ := vs.rep wf
  have ext : EndExtension b.nodes a.nodes := by
    constructor
    · rw [← hb.nodesEq,← ha.nodesEq]
      exact nodes_sub nodes
    · intro y hy x hx hyx
      have hsub := hyx.trans (b.greatest.2 _ hx)
      rw [← ha.nodesEq] at hy
      obtain ⟨Y,e,tag⟩ := hy
      rw [← hb.nodesEq]
      refine ⟨Y,e,back _ tag ?_⟩
      rw [fstM_opairM]
      apply points_sub.mp
      rwa [e,hb.coords]
  have sub : b.top.1 ⊆ points X := by
    rw [← hb.coords]
    exact points_sub.mpr inside
  have tr : ∀ i ∈ a.mat.verts, i ∈ points X → i ∈ b.mat.verts :=
    fun i hi ix => (hb.vertex_iff i).mp (trace i ((ha.vertex_iff i).mpr hi) ix)
  have reflects : Matrix.Reflects a.mat b.mat (points X) ζ := by
    refine ⟨b.support.trans sub,tr,
      fun Y hy => (b.greatest.2 _ (b.active hy)).trans sub,?_,?_,?_⟩
    · intro i hi j hj ne ix jx
      apply (hb.edgeEq i (tr i hi ix) j (tr j hj jx) ne _).mp
      exact agree i j _ ix jx ((ha.edgeEq i hi j hj ne _).mpr rfl)
    · intro i hi j hj ne
      rw [hb.rank] at lt
      exact (b.low i hi j hj ne).trans lt
    · intro Y hy lt' i hi iy
      rw [← ha.sides] at hy
      obtain ⟨Z,e,tag⟩ := hy
      rw [← e] at iy
      apply (ha.vertex_iff i).mp
      apply avoid _ tag _ i ((hb.vertex_iff i).mpr hi)
      · rw [fstM_opairM]; exact iy
      · rw [sndM_opairM]; exact lt'
  obtain ⟨u,en,et,ea,eb,cross⟩ :=
    Approx.merge_reflected ((ha.side_iff X ζ).mp active) ext reflects hc
  have bd : Bounded κ (nodeCode q) := by
    intro z hz
    obtain ⟨Y,r,hY,rfl⟩ := vq.node_mem hz
    exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hY,r.property⟩
  obtain ⟨w,vw,hw⟩ := represent u bd ha.smallNodes ha.smallTop
    (ha.nodesEq.trans en.symm) (by rw [et]; exact ha.coords)
  refine ⟨w,vw,(ple_iff_extends vq vw ha hw).mpr ea,(ple_iff_extends vs vw hb hw).mpr eb,?_⟩
  intro i hi ix j hj nj
  have ai := (ha.vertex_iff _).mp hi
  have bj := (hb.vertex_iff _).mp hj
  have ne : i ≠ j := fun e => nj (e ▸ hi)
  apply (hw.edgeEq i (ea.2.1 ai) j (eb.2.1 bj) ne c).mpr
  exact cross i ai ix j bj (fun e => nj ((ha.vertex_iff _).mpr e))

#print axioms master_compat
end Code
end E949.Prep
