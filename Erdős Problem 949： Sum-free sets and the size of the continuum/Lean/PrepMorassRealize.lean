import PrepMorassGood
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

open scoped Classical in
noncomputable def colour (p i j : M) : Level M :=
  if h : ∃ c, coloured p i j c then Classical.choose h else ⊥

theorem nodes_small {n : M} :
    ∃ f : M → Node M (Level M), nodes n ⊆ f '' points n := by
  classical
  letI : Nonempty (Level M) := ⟨⊥⟩
  let level := Function.invFun (Level.val (M := M))
  have key : ∀ r : Level M, level r.val = r :=
    Function.leftInverse_invFun (show Function.Injective (Level.val (M := M)) from fun _ _ h => Subtype.ext h)
  refine ⟨fun z => (points (fstM z),level (sndM z)),?_⟩
  rintro ⟨s,r⟩ ⟨X,e,hx⟩
  refine ⟨opairM X r.val,hx,?_⟩
  simp only [fstM_opairM,sndM_opairM,key]
  exact Prod.ext e rfl

variable {κ p : M} (h : Valid κ p)
include h
theorem Valid.colour_eq {i j : M} {c : Level M} (hc : coloured p i j c) : colour p i j = c := by
  unfold colour
  rw [dif_pos (show ∃ c, coloured p i j c from ⟨c,hc⟩)]
  exact h.color_unique (Classical.choose_spec _) hc

theorem Valid.colour_spec {i j : M} (hi : i ∈ₘ vertCode p) (hj : j ∈ₘ vertCode p) (ne : i ≠ j) :
    coloured p i j (colour p i j) := by
  obtain ⟨c,hc⟩ := h.color_exists hi hj ne
  rwa [h.colour_eq hc]

theorem Valid.colour_rule {i j : M} {c : Level M} (hc : coloured p i j c) :
    coloured p j i c ∧ c.val ∈ₘ sndM (topCode p) ∧
    ∀ b, b ∈ₘ sideCode p → i ∈ₘ fstM b → j ∈ₘ fstM b → c.val ∈ₘ sndM b := by
  have k := h.2.2.2.2.2 _ hc
  simp only [fstM_opairM,sndM_opairM] at k
  exact k

theorem Valid.symm (i j : M) : colour p i j = colour p j i := by
  by_cases hc : ∃ c, coloured p i j c
  · obtain ⟨c,hc⟩ := hc
    exact (h.colour_eq hc).trans (h.colour_eq (h.colour_rule hc).1).symm
  · have hr : ¬ ∃ c, coloured p j i c := fun ⟨c,m⟩ => hc ⟨c,(h.colour_rule m).1⟩
    simp [colour,hc,hr]

theorem Valid.rep [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M))) :
    ∃ a : Approx M (Level M), Represents κ p a := by
  obtain ⟨X,r,sub,ht⟩ := h.top_mem
  obtain ⟨_,_,v,s,cn,ct,fv,fs⟩ := h.2.1
  rw [ht,fstM_opairM] at v ct
  obtain ⟨f,small⟩ := nodes_small (n := sideCode p)
  have sideFinite : (nodes (sideCode p)).Finite :=
    (((finite_absolute wf _).mp fs).image f).subset small
  have sc : nodes (sideCode p) ⊆ nodes (nodeCode p) := by
    rintro z ⟨Y,e,m⟩
    exact ⟨Y,e,s _ m⟩
  have low : ∀ i ∈ points (vertCode p), ∀ j ∈ points (vertCode p), i ≠ j → colour p i j < r := by
    intro i hi j hj ne
    have lt := (h.colour_rule (h.colour_spec hi hj ne)).2.1
    rw [ht,sndM_opairM] at lt
    exact lt
  have bd : ∀ z ∈ nodes (sideCode p), ∀ i ∈ points (vertCode p), ∀ j ∈ points (vertCode p),
      i ≠ j → i ∈ z.1 → j ∈ z.1 → colour p i j < z.2 := by
    rintro z ⟨Y,e,m⟩ i hi j hj ne
    rw [← e]
    have t := (h.colour_rule (h.colour_spec hi hj ne)).2.2 _ m
    rw [fstM_opairM,sndM_opairM] at t
    exact t
  obtain ⟨g,sg⟩ := nodes_small (n := nodeCode p)
  have count : (nodes (nodeCode p)).Countable :=
    ((Set.to_countable (points (nodeCode p))).image g).mono sg
  let a : Approx M (Level M) :=
    ⟨_,_,⟨_,_,colour p,(finite_absolute wf _).mp fv,sideFinite,h.symm,bd⟩,h.good,
      h.greatest ht,v,sc,low,count,Set.to_countable _⟩
  refine ⟨a,h.normal,?_,?_,?_,cn,?_,rfl,rfl,rfl,?_⟩
  · unfold focused; rw [ht,fstM_opairM]
  · rw [ht,fstM_opairM]
  · rw [ht,fstM_opairM]; exact sub
  · rw [ht,fstM_opairM]; exact ct
  · intro i hi j hj ne c
    change coloured p i j c ↔ colour p i j = c
    exact ⟨h.colour_eq,fun e => e ▸ h.colour_spec hi hj ne⟩

#print axioms Valid.rep
end E949.Prep.Code
