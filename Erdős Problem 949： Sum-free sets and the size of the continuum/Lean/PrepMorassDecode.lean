import PrepMorassCode
import PrepMasterLevel
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def nodes (n : M) : Family M (Level M) :=
  {z | ∃ X : M, points X = z.1 ∧ tagged n X z.2.val}

theorem mem_nodes (n X : M) (r : Level M) :
    (points X,r) ∈ nodes n ↔ tagged n X r.val := by
  constructor
  · rintro ⟨Y,h,hy⟩
    have e : Y = X := points_inj h
    exact e ▸ hy
  · exact fun h => ⟨X,rfl,h⟩

theorem nodes_union (n m : M) : nodes (n ∪ₘ m) = nodes n ∪ nodes m := by
  ext z
  simp only [nodes,Set.mem_ofPred_eq,tagged,mem_unionM,Set.mem_union]
  grind

theorem nodes_insert (n X : M) (r : Level M) :
    nodes (insertM (opairM X r.val) n) = insert (points X,r) (nodes n) := by
  ext z
  constructor
  · rintro ⟨Y,he,h⟩
    rcases (tagged_insert n X _ _ _).mp h with ⟨rfl,hr⟩|h
    · exact Or.inl (Prod.ext he.symm (show z.2 = r from Subtype.ext hr))
    · exact Or.inr ⟨Y,he,h⟩
  · rintro (rfl|⟨Y,he,h⟩)
    · exact ⟨X,rfl,(tagged_insert _ _ _ _ _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨Y,he,(tagged_insert _ _ _ _ _).mpr (Or.inr h)⟩

def focused (p X : M) (r : Level M) : Prop := topCode p = opairM X r.val

def vertex (p i : M) : Prop := i ∈ₘ vertCode p
def coloured (p i j : M) (c : Level M) : Prop := edge (edgeCode p) i j c.val

@[simp] theorem focus_pack (n X : M) (r : Level M) (v s e : M) :
    focused (pack n (opairM X r.val) v s e) X r := by simp [focused]
@[simp] theorem vertex_pack (n t v s e i : M) :
    vertex (pack n t v s e) i ↔ i ∈ₘ v := by simp [vertex]
@[simp] theorem colour_pack (n t v s e i j : M) (r : Level M) :
    coloured (pack n t v s e) i j r ↔ edge e i j r.val := by simp [coloured]
#print axioms nodes_insert
#print axioms nodes_union
end E949.Prep.Code
