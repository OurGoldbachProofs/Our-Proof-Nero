import DoubleAssemble
import DoubleCandidate
import EncColorFamily
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Double
open E949.External E949.Enc E949.Enc.Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ E A : M} {idx : ι → M} {K : Data ι α} {f closed b low : M → M}

include wf in
theorem actual (R : RealizesPieces idx (rat F) K A)
    (hi : Function.Injective idx) (ki : Set.range idx = members κ)
    (card : IsCardinalM κ) (unc : omegaM M ∈ₘ κ)
    (lim : ∀ μ, μ ∈ₘ κ → IsInfCardinalM μ → succCardM μ ∈ₘ κ)
    (g : FrameInputs M) (hs : HeightSpec κ g.ht b low)
    (rk : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → g.pair x y ∈ₘ succCardM (omegaM M))
    (dc : DefFn1 M closed)
    (cc : ∀ r, IsFiniteM r → CardLeM (closed r) (omegaM M))
    (mono : ∀ r t, r ⊆ₘ t → closed r ⊆ₘ closed t)
    (hE : CardLeM κ E) (sub : E ⊆ₘ vectors κ (ratSetM F) (rat F 0))
    (df : DefFn1 M f) (hf : ∀ x, x ∈ₘ E → f x ∈ₘ A) :
    ∃ cond enum : M → M, ∃ hc : DefFn1 M cond, ∃ he : DefFn1 M enum,
      (∀ x, x ∈ₘ E → cond x ∈ₘ A ∧ ExtendsM (cond x) (f x) ∧ sndM (cond x) = sndM (f x)) ∧
      (∀ p, p ∈ₘ A → IsBijM (enum p) (length p) (fstM p)) ∧
      Input κ E (fun x => fstM (cond x)) mark g.ht closed
        (coarse hc he g.dcompare g.dcl defMark (ratSetM F))
        (fine hc he g.dcompare g.dcl defMark g.dpair g.dht
          (maximum (fun x => fstM (cond x)) g.dht) (ratSetM F))
        (ratSetM F) b low (maximum (fun x => fstM (cond x)) g.dht)
        (exactPalette (ratSetM F) (omegaPalette F)) (typePalette (ratSetM F) (omegaPalette F)) := by
  obtain ⟨cond,hc,ext,_,fin,bounded,graph⟩ :=
    candidates R wf hi (rat_inj F) ki (rat_range F wf) sub df hf
  obtain ⟨enum,he,bij,pulls⟩ := enumerate_pieces F wf R hi ki ⟨card,card.1.1 _ unc⟩
  refine ⟨cond,enum,hc,he,ext,bij,?_⟩
  exact assemble card unc lim hE hs dc cc mono hc he g.dcompare g.dcl g.dpair rk
    (cardLeM_ratSetM F) (omegaPalette_countable F wf) fin bounded graph
    (fun x hx => bij _ (ext x hx).1) (fun x hx => pulls _ (ext x hx).1)

#print axioms actual
end E949.Double
