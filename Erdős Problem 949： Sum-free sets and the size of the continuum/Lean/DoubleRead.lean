import DoubleCandidate
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {K : Data ι α} {A κ E Q : M} {f : M → M}


theorem read_candidates (R : RealizesPieces idx rat K A)
    (wf : WellFounded (L_ZFC.Mem (M := M))) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (ki : Set.range idx = members κ)
    (qr : Set.range rat = members Q) (sub : E ⊆ₘ vectors κ Q (rat 0))
    (hf : ∀ x, x ∈ₘ E → f x ∈ₘ A)
    (graph : ∀ x, x ∈ₘ E → x ∈ₘ finSubM (fstM (f x) ×ₘ Q)) :
    ∃ (P : M → Piece ι) (v : M → ι → ℚ),
      (∀ x, x ∈ₘ E → RepPiece idx rat (f x) (P x)) ∧
      (∀ x, x ∈ₘ E → Valid K (P x)) ∧
      (∀ x, x ∈ₘ E → Supported (P x).coords (v x)) ∧
      (∀ x, x ∈ₘ E → ∀ a, a ∈ (P x).coords ↔ idx a ∈ₘ fstM (f x)) ∧
      (∀ x, x ∈ₘ E → ∃ t : ι →₀ ℚ, encode idx rat t = x ∧ ⇑t = v x) := by
  classical
  have allP : ∀ x, ∃ P, x ∈ₘ E → RepPiece idx rat (f x) P ∧ Valid K P := by
    intro x
    by_cases hx : x ∈ₘ E
    · obtain ⟨P,hP⟩ := (R.codes _).mp (hf x hx)
      exact ⟨P,fun _ => hP⟩
    · exact ⟨emptyPiece ι,fun h => (hx h).elim⟩
  have allV : ∀ x, ∃ t : ι →₀ ℚ, x ∈ₘ E → encode idx rat t = x := by
    intro x
    by_cases hx : x ∈ₘ E
    · obtain ⟨t,ht⟩ := (vectors_iff wf hi hr ki qr x).mp (sub x hx)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose P hP using allP
  choose t ht using allV
  refine ⟨P,fun x => ⇑(t x),fun x hx => (hP x hx).1,fun x hx => (hP x hx).2,
    ?_,?_,fun x hx => ⟨t x,ht x hx,rfl⟩⟩
  · intro x hx
    have eq : members x = Graph idx rat (t x) :=
      (congrArg members (ht x hx)).symm.trans (members_encode idx rat (t x))
    apply (graph_supported hi (hP x hx).1.2.1 eq).mp
    intro a ha
    obtain ⟨b,hb⟩ := mem_domM.mp ha
    exact (opairM_mem_prodM.mp ((mem_finSubM.mp (graph x hx)).1 _ hb)).1
  · intro x hx a
    change a ∈ (P x).coords ↔ idx a ∈ members (fstM (f x))
    rw [(hP x hx).1.2.1]
    constructor
    · exact fun h => ⟨a,h,rfl⟩
    · rintro ⟨b,hb,e⟩
      exact hi e ▸ hb

#print axioms read_candidates
end E949.Double
