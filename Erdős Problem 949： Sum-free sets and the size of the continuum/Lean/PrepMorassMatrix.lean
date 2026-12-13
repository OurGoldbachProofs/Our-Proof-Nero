import PrepMaster
import PrepMorassChain
namespace E949.Prep
variable {ι α : Type} [LinearOrder α] [OrderBot α]

structure Approx (ι α : Type) [LinearOrder α] [OrderBot α] where
  nodes : Family ι α
  top : Node ι α
  mat : Matrix ι α
  good : Good nodes
  greatest : TopNode nodes top
  support : mat.verts ⊆ top.1
  active : mat.side ⊆ nodes
  low : ∀ i ∈ mat.verts, ∀ j ∈ mat.verts, i ≠ j → mat.col i j < top.2
  small : nodes.Countable
  count : top.1.Countable

namespace Approx
variable {p q : Approx ι α}

def Extends (r p : Approx ι α) := EndExtension p.nodes r.nodes ∧ r.mat.Extends p.mat

structure Twin (p q : Approx ι α) (f : ι → ι) : Prop where
  maps : ∀ y ∈ p.nodes, (f '' y.1,y.2) ∈ q.nodes
  fixes : ∀ i ∈ p.top.1 ∩ q.top.1, f i = i
  vertex : ∀ i ∈ p.mat.verts, f i ∈ q.mat.verts
  edge : ∀ i ∈ p.mat.verts, ∀ j ∈ p.mat.verts, i ≠ j →
    q.mat.col (f i) (f j) = p.mat.col i j

variable {f g : ι → ι}

theorem Twin.proj (h : Twin p q f) : Projection q.nodes p.nodes := by
  apply projection_of_map f h.maps
  intro x hx y hy i hi
  exact h.fixes i ⟨p.greatest.2 y hy hi.2,q.greatest.2 x hx hi.1⟩

theorem Twin.reflect (h : Twin p q f) (k : Twin q p g) :
    Matrix.Reflects p.mat q.mat q.top.1 q.top.2 := by
  refine ⟨q.support,?_,fun Y hy => q.greatest.2 Y (q.active hy),?_,q.low,?_⟩
  · intro i hi hq
    exact h.fixes i ⟨p.support hi,hq⟩ ▸ h.vertex i hi
  · intro i hi j hj ne iq jq
    have he := h.edge i hi j hj ne
    rwa [h.fixes i ⟨p.support hi,iq⟩,h.fixes j ⟨p.support hj,jq⟩] at he
  · intro Y hy _ i hi iy
    have eq := k.fixes i ⟨q.support hi,p.greatest.2 Y (p.active hy) iy⟩
    exact eq ▸ k.vertex i hi

theorem Twin.compatible (h : Twin p q f) (k : Twin q p g)
    (ab : ¬ p.top.1 ⊆ q.top.1) (ba : ¬ q.top.1 ⊆ p.top.1)
    (u : α) (pu : p.top.2 < u) (qu : q.top.2 < u) :
    ∃ r : Approx ι α, r.Extends p ∧ r.Extends q := by
  have hz := q.good.pos _ q.greatest.1
  have t := h.reflect k
  have up : ∀ x ∈ p.nodes ∪ q.nodes, x.1 ⊂ p.top.1 ∪ q.top.1 ∧ x.2 < u := by
    rintro x (hx|hx)
    · have sub := p.greatest.2 x hx
      exact ⟨⟨sub.trans Set.subset_union_left,
        fun e => ba (Set.subset_union_right.trans (e.trans sub))⟩,
        (p.good.mono x hx _ p.greatest.1 sub).trans_lt pu⟩
    · have sub := q.greatest.2 x hx
      exact ⟨⟨sub.trans Set.subset_union_right,
        fun e => ab (Set.subset_union_left.trans (e.trans sub))⟩,
        (q.good.mono x hx _ q.greatest.1 sub).trans_lt qu⟩
  obtain ⟨ok,top,ext⟩ := (p.good.join q.good k.proj h.proj).cap
    (p.top.1 ∪ q.top.1,u) (hz.trans qu) up
  have right : EndExtension q.nodes (p.nodes ∪ q.nodes) := by
    rw [Set.union_comm]; exact h.proj.join
  let m : Matrix ι α := ⟨_,_,Matrix.merged p.mat q.mat ⊥,
    p.mat.finiteV.union q.mat.finiteV,p.mat.finiteS.union q.mat.finiteS,
    Matrix.merged_symm _ _ _,t.valid hz⟩
  have lo : ∀ i ∈ m.verts, ∀ j ∈ m.verts, i ≠ j → m.col i j < u := by
    intro i _ j _ ne
    change Matrix.merged p.mat q.mat ⊥ i j < u
    unfold Matrix.merged
    split
    · next a => exact (p.low i a.1 j a.2 ne).trans pu
    · split
      · next a => exact (q.low i a.1 j a.2 ne).trans qu
      · exact hz.trans qu
  refine ⟨⟨_,_,m,ok,top,Set.union_subset_union p.support q.support,
    (Set.union_subset_union p.active q.active).trans (Set.subset_insert _ _),
    lo,(p.small.union q.small).insert _,p.count.union q.count⟩,
    ⟨k.proj.join.trans ext,Set.subset_union_left,Set.subset_union_left,?_⟩,
    ⟨right.trans ext,Set.subset_union_right,Set.subset_union_right,?_⟩⟩
  · intro i hi j hj _
    exact ite_eq_left ⟨hi,hj⟩
  · intro i hi j hj ne
    exact t.right ⊥ hi hj ne

#print axioms Twin.compatible
end Approx
end E949.Prep
