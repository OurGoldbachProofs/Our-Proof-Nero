import HistoryActual
import HistorySelectedHit
import DoubleAvoid
import DoubleRead
import EncNegative
import Prepared949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Prep.Output
open E949.Double E949.Enc E949.Enc.Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    {κ : M} {height b low : M → M} {rank : M → M → M}
    {cover : M → M → M → Prop}

set_option maxHeartbeats 1600000 in
theorem pairing (out : Output κ height b low rank cover)
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : M) (R : RealizesPieces (Subtype.val : ↥(members κ) → M) (rat F) out.coords A)
    (H : Family A (vectors κ (ratSetM F) (rat F 0))) :
    Pairing H.poset (vectors κ (ratSetM F) (rat F 0)) (spectrumMap A)
      (vectorAdd κ (ratSetM F) (rat F 0) (def_ratAdd F)) := by
  let idx : ↥(members κ) → M := Subtype.val
  have hi : Function.Injective idx := Subtype.val_injective
  have ki : Set.range idx = members κ := Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact i.property,
    fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have inf : IsInfCardinalM κ := ⟨out.card,out.card.1.1 _ out.unc⟩
  have oo := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  have lo : ∀ i j : Level M, i.val ∈ₘ j.val ↔ i < j := fun _ _ => Iff.rfl
  have ht : ∀ i, out.frame.ht (idx i) = (out.coords.ht i).val := fun _ => rfl
  have pr : ∀ i j, out.frame.pair (idx i) (idx j) = (out.coords.pair i j).val := fun _ _ => rfl
  have cl : ∀ i j k, out.frame.cl (idx i) (idx j) (idx k) ↔ k ∈ out.coords.closure i j :=
    fun _ _ _ => Iff.rfl
  have pos := out.positive_level
  have law : ∀ x y : ↥(members κ) →₀ ℚ, vectorAdd κ (ratSetM F) (rat F 0) (def_ratAdd F)
      (encode idx (rat F) x) (encode idx (rat F) y) = encode idx (rat F) (x+y) :=
    (presentation F wf idx hi ki).law
  intro E sub eq f df good
  have hE : CardLeM κ E := cardLeM_of_cardEqM (cardEqM_symm
    (cardEqM_trans eq (vectors_card F inf)))
  obtain ⟨cond,enum,hc,he,ext,bij,input⟩ :=
    actual F wf R hi ki out.card out.unc out.lim out.frame out.toHeightSpec out.countable
      (defClosed κ out.defCover) (cc κ out.defCover out.count) (mono κ out.defCover)
      hE sub df (fun x hx => (good x hx).1)
  have mem := fun x hx => (ext x hx).1
  obtain ⟨P,v,rep,valid,support,_,values⟩ :=
    read_candidates R wf hi (rat_inj F) ki (rat_range F wf) sub mem input.graph
  have bij' := fun x hx => bij _ (mem x hx)
  have read := read_actual F wf hi hc he out.frame out.coords lo ht pr cl pos rep valid bij' values
    ki Level.ordinal support
  obtain ⟨neg,dbl⟩ := avoid_spectrum H hi (rat_inj F) law good ext rep values
  have hit : CandidateHit E out.coords P v := by
    refine input.candidate_hit wf out.coords hi
      (fun x hx => isOrdinalM_mem oo (out.heightMem x hx)) out.defRank
      (fun x hx y hy => isOrdinalM_mem oo (out.countable x hx y hy)) out.symm
      out.strong out.late out.leaf read
      (fun x y _ => out.ge _ x.property _ y.property)
      (fun a b z _ => (cl a b z).mp) neg dbl ?_ ?_
    · intro u hu a entry
      obtain ⟨x,hx,ex⟩ := values u hu
      rw [← ex]
      exact mark_nonzero hx (mem_domM.mpr entry)
    · intro u w hu hw r s t root same
      obtain ⟨a,send,m,corr,_⟩ := coarse_mirror F wf hi hc he out.frame out.coords lo ht pr cl pos
        rep valid bij' values u w hu hw r s t root same
      exact ⟨a,send,m,corr⟩
  exact lift_back H good ext (hit.lift R H hi (rat_inj F) mem rep values law)

#print axioms pairing
end E949.Prep.Output
