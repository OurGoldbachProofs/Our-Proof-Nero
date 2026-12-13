import EncGrammar
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
open E949.Iso E949.External E949.Restriction E949.Restriction.Padding E949.History
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type}
    [LinearOrder α] [OrderBot α]
    {idx : ι → M} {P : Piece ι} {K E S : M}
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))

/-- The internal spectrum order is separated from pairs of finite supports
and spectra using a test for the future copies. -/
noncomputable def pieces (K : M) {test : M → M → Prop} (dt : Def2 M test) :=
  sepM (finSubM K ×ₘ powersetM (vectors K (ratSetM F) (rat F 0)))
    (comp₂ ((def_grammar F K).and dt) defFn1_fstM defFn1_sndM)

variable {test : M → M → Prop} (dt : Def2 M test)

include wf
theorem mem_pieces {p : M} :
    p ∈ₘ pieces F K dt ↔ ∃ E S : M, p = opairM E S ∧ E ∈ₘ finSubM K ∧
      grammar F K E S ∧ test E S := by
  rw [pieces,mem_sepM]
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨E,he,S,_,rfl⟩ := mem_prodM.mp hp
    exact ⟨E,S,rfl,he,by simpa only [fstM_opairM,sndM_opairM] using h⟩
  · rintro ⟨E,S,rfl,he,hg,ht⟩
    have incl : S ⊆ₘ vectors K (ratSetM F) (rat F 0) :=
      fun x hx => ((vectors_domain _ _ (mem_finSubM.mp he).1).mp
        (grammar_sub F wf hg x hx)).1
    refine ⟨opairM_mem_prodM.mpr ⟨he,mem_powersetM.mpr incl⟩,?_⟩
    simpa only [fstM_opairM,sndM_opairM] using And.intro hg ht

theorem realizes (data : Data ι α) (hi : Function.Injective idx)
    (ki : Set.range idx = members K) (hk : IsInfCardinalM K)
    (valid : ∀ (E S : M), E ∈ₘ finSubM K → S ⊆ₘ vectors E (ratSetM F) (rat F 0) →
      ∀ P : Piece ι, Carried P.coords P.spectrum →
        RepPiece idx (rat F) (opairM E S) P →
        (test E S ↔ Restriction.Condition Move Good (full (frame data P)))) :
    RealizesPieces idx (rat F) data (pieces F K dt) := by
  constructor
  · intro p
    rw [mem_pieces F wf dt]
    constructor
    · rintro ⟨E,S,rfl,he,g,t⟩
      have small := grammar_sub F wf g
      obtain ⟨sub,fin⟩ := mem_finSubM.mp he
      obtain ⟨P,car,rep⟩ := repPiece_exists F wf hi ki sub fin small
      exact ⟨P,rep,car,grammar_syntax F wf data hi hk sub car rep g,
        (valid E S he small P car rep).mp t⟩
    · rintro ⟨P,hp,car,syn,good⟩
      obtain ⟨E,S,he,g,rep⟩ := syntax_code F wf data hi ki hk car syn
      exact ⟨E,S,rep_piece_eq F hp rep,he,g,(valid E S he (grammar_sub F wf g) P car rep).mpr good⟩
  · rintro P ⟨car,syn,_⟩
    obtain ⟨E,S,_,_,rep⟩ := syntax_code F wf data hi ki hk car syn
    exact ⟨_,rep⟩

#print axioms realizes
end E949.Enc
