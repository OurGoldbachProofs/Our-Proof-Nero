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


theorem add_vertex {κ p i : M} (vp : Valid κ p)
    {a : Approx M (Level M)} (hp : Represents κ p a) (hi : i ∈ a.top.1) :
    ∃ q, ple (poset κ) q p ∧ Valid κ q ∧ i ∈ₘ vertCode q := by
  classical
  let c : M → M → Level M := fun x y =>
    if x ∈ a.mat.verts ∧ y ∈ a.mat.verts then a.mat.col x y else ⊥
  have sym : ∀ x y, c x y = c y x := by
    intro x y
    unfold c
    rw [a.mat.symm x y]
    split_ifs <;> tauto
  have bd : ∀ z ∈ a.mat.side, ∀ x ∈ insert i a.mat.verts, ∀ y ∈ insert i a.mat.verts,
      x ≠ y → x ∈ z.1 → y ∈ z.1 → c x y < z.2 := by
    intro z hz x _ y _ ne hx hy
    unfold c
    split
    · next h => exact a.mat.bound _ hz _ h.1 _ h.2 ne hx hy
    · exact a.good.pos _ (a.active hz)
  have low : ∀ x ∈ insert i a.mat.verts, ∀ y ∈ insert i a.mat.verts, x ≠ y → c x y < a.top.2 := by
    intro x _ y _ ne
    unfold c
    split
    · next h => exact a.low _ h.1 _ h.2 ne
    · exact a.good.pos _ a.greatest.1
  let b : Approx M (Level M) :=
    ⟨_,_,⟨_,_,c,a.mat.finiteV.insert i,a.mat.finiteS,sym,bd⟩,a.good,a.greatest,
      Set.insert_subset hi a.support,a.active,low,a.small,a.count⟩
  obtain ⟨q,vq,hq⟩ := represent b (show Bounded κ (nodeCode p) from vp.parts.2.1)
    hp.smallNodes hp.smallTop hp.nodesEq hp.coords
  refine ⟨q,(ple_iff_extends vp vq hp hq).mpr ?_,vq,(hq.vertex_iff i).mpr (Set.mem_insert _ _)⟩
  exact ⟨⟨Set.Subset.refl _,fun _ h _ _ _ => h⟩,Set.subset_insert _ _,Set.Subset.refl _,
    fun x hx y hy _ => if_pos ⟨hx,hy⟩⟩

theorem start_vertex {κ i : M} (hi : i ∈ₘ κ) :
    ∃ q, Valid κ q ∧ i ∈ₘ vertCode q := by
  obtain ⟨u,hu⟩ := exists_gt (⊥ : Level M)
  let X := pairM i i
  let t := opairM X u.val
  have sub : X ⊆ₘ κ := by
    intro x hx
    have eq := (mem_pairM.mp hx).elim id id
    exact eq.symm ▸ hi
  have bd : Bounded κ (pairM t t) := by
    intro z hz
    have eq := (mem_pairM.mp hz).elim id id
    rw [eq]
    exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr sub,u.property⟩
  have eq : nodes (pairM t t) = {(points X,u)} := by
    ext z
    constructor
    · rintro ⟨Y,e,m⟩
      have he : opairM Y z.2.val = t := (mem_pairM.mp m).elim id id
      obtain ⟨rfl,hr⟩ := opairM_inj he
      exact Prod.ext e.symm (Subtype.ext hr)
    · rintro rfl
      exact (mem_nodes _ _ _).mpr (mem_pairM.mpr (Or.inl rfl))
  have emp : Good (∅ : Family M (Level M)) := by constructor <;> simp
  obtain ⟨good,great,_⟩ := emp.cap (points X,u) hu (by simp)
  let m : Matrix M (Level M) :=
    ⟨{i},∅,fun _ _ => ⊥,Set.finite_singleton _,Set.finite_empty,fun _ _ => rfl,by simp⟩
  have fin : (points X).Finite := (Set.finite_singleton i).subset
    (fun _ h => (mem_pairM.mp h).elim id id)
  let a : Approx M (Level M) := ⟨_,_,m,good,great,Set.singleton_subset_iff.mpr
    (mem_pairM.mpr (.inl rfl)),Set.empty_subset _,fun _ _ _ _ _ => hu,
    Set.countable_empty.insert _,fin.countable⟩
  obtain ⟨q,hq,rep⟩ := represent a bd (CH.countable_singleton _) (CH.countable_singleton i) (by change nodes (pairM t t) = insert (points X,u) ∅; simpa using eq) rfl
  exact ⟨q,hq,(rep.vertex_iff i).mpr rfl⟩
#print axioms add_vertex
#print axioms start_vertex
end E949.Prep.Code
