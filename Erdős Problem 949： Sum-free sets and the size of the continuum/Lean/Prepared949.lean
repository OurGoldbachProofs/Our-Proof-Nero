import PrepOutput
import EncNegative
import CHPositive
import Ground949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Output
open E949.Enc E949.External
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ : M} {height b low : M → M} {rank : M → M → M} {cover : M → M → M → Prop}
  (out : Output κ height b low rank cover)

def frame : FrameInputs M :=
  ⟨height,rank,cover,out.defHeight,out.defRank,out.defCover⟩

def coords : Data ↥(members κ) (Level M) where
  ht i := ⟨height i.val,out.heightMem _ i.property⟩
  pair i j := ⟨rank i.val j.val,out.countable _ i.property _ j.property⟩
  closure i j := {k | cover i.val j.val k.val}

include out in
theorem positive_level (i : ↥(members κ)) : ⊥ < out.coords.ht i := by
  apply lt_of_le_of_ne bot_le
  intro e
  obtain ⟨z,hz⟩ := out.positive i.val i.property
  have eq : emptyM M = height i.val := congrArg Level.val e
  rw [← eq] at hz
  exact notMem_emptyM z hz

include out in
theorem infinite_card : IsInfCardinalM κ :=
  ⟨out.card,out.card.1.1 _ out.unc⟩

include out in
theorem not_successor (μ : M) (hm : IsInfCardinalM μ) : κ ≠ succCardM μ := by
  intro eq
  have below : μ ∈ₘ κ := eq.symm ▸ (succCardM_spec hm.1).2.2.1
  exact mem_irreflM κ (eq.symm ▸ out.lim μ below hm)

theorem negative [Countable M] (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M)))
    (pair : ∀ A : M, RealizesPieces Subtype.val (rat F) out.coords A →
      ∀ H : Family A (vectors κ (ratSetM F) (rat F 0)),
      Pairing H.poset (vectors κ (ratSetM F) (rat F 0)) (spectrumMap A)
        (vectorAdd κ (ratSetM F) (rat F 0) (def_ratAdd F))) :
    Consistent (insert sentence949.not ZFC) := by
  exact main_negative F wf out.infinite_card out.frame out.coords
    Subtype.val_injective (Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,
      fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) out.positive_level
    (succCardM_isRegular ⟨omegaM_isCardinal,subM_refl _⟩)
    out.strong out.count out.not_successor out.power pair
#print axioms negative
end E949.Prep.Output
