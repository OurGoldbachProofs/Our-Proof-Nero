import EncSyntaxDecode
import EncSyntaxEncode
import EncAtlasSpaces
import EncPieceSpace
import EncPosetMerge
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
open E949.Iso E949.External E949.Restriction E949.Restriction.Padding
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type}
    [LinearOrder α] [OrderBot α]
    {idx : ι → M} {P : Piece ι} {K E S : M}
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))

def grammar (K E S : M) :=
  GeneratedM (vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F))
    (def_vectorAdd _ _ _ _) (atlas K (ratSetM F) (rat F 0))
    (vectors E (ratSetM F) (rat F 0)) S

theorem def_grammar (K : M) : Def2 M (grammar F K) := by
  apply curry₂
  have h := comp₂ (generatedM_def _ (def_vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F))
    (atlas K (ratSetM F) (rat F 0))) (defFn1_fstM.comp (def_vectors (ratSetM F) (rat F 0))) defFn1_sndM
  exact h

include wf
theorem grammar_sub (g : grammar F K E S) :
    S ⊆ₘ vectors E (ratSetM F) (rat F 0) := GeneratedM.sub g wf

theorem grammar_syntax (data : Data ι α) (hi : Function.Injective idx) (hk : IsInfCardinalM K)
    (sub : E ⊆ₘ K) (car : Carried P.coords P.spectrum)
    (rep : RepPiece idx (rat F) (opairM E S) P) (g : grammar F K E S) :
    HasSyntax (frame data P) := by
  have he : idx '' P.coords = members E := by simpa only [fstM_opairM] using rep.2.1.symm
  letI : Fintype P.coords := P.finite.fintype
  let a := (Fintype.equivFin P.coords).symm
  let e := pieceEnum hi he a
  let A := finitePresentation F wf e sub
  have hdec := ((repPiece_iff F wf hi he sub car a e (pieceEnum_val hi he a)).mp rep).2
  refine ⟨_,a,?_⟩
  change Syntax949.Generated (pull a '' (pull Subtype.val '' P.spectrum))
  rw [← hdec]
  exact decode_generated (atlas_spaces F wf hk) wf A rfl g

theorem syntax_code (data : Data ι α) (hi : Function.Injective idx)
    (ki : Set.range idx = members K) (hk : IsInfCardinalM K)
    (car : Carried P.coords P.spectrum) (syn : HasSyntax (frame data P)) :
    ∃ E S : M, E ∈ₘ finSubM K ∧ grammar F K E S ∧ RepPiece idx (rat F) (opairM E S) P := by
  obtain ⟨E,hE,eE⟩ := finite_realize (P.finite.image idx)
  have sub : E ⊆ₘ K := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := (Set.ext_iff.mp eE z).mp hz
    exact (Set.ext_iff.mp ki _).mp ⟨i,rfl⟩
  obtain ⟨n,a,hs⟩ := syn
  let e := pieceEnum hi eE.symm a
  let A := finitePresentation F wf e sub
  have mem : A.U ∈ₘ atlas K (ratSetM F) (rat F 0) := atlas_space_mem sub hE
  obtain ⟨S,g,small,eq⟩ := encode_generated (def_vectorAdd _ _ _ _) (atlas_spaces F wf hk)
    wf A mem rfl hs
  exact ⟨E,S,mem_finSubM.mpr ⟨sub,hE⟩,g,
    (repPiece_iff F wf hi eE.symm sub car a e (pieceEnum_val hi eE.symm a)).mpr ⟨small,eq⟩⟩

omit wf in
theorem rep_piece_eq {p q : M} (hp : RepPiece idx (rat F) p P)
    (hq : RepPiece idx (rat F) q P) : p = q := by
  have e : fstM p = fstM q := extM fun z => Set.ext_iff.mp (hp.2.1.trans hq.2.1.symm) z
  have f : sndM p = sndM q := extM fun z => (hp.2.2 z).trans (hq.2.2 z).symm
  exact hp.1.trans ((congrArg₂ opairM e f).trans hq.1.symm)

#print axioms grammar_syntax
#print axioms syntax_code
end E949.Enc
