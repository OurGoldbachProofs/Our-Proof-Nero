import EncVectorPull
import EncSyntaxEquiv
import EncPalette

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {E K S f n : M}

noncomputable def bijEquiv {f n E : M} (h : IsBijM f n E) : members n ≃ members E :=
  Equiv.ofBijective (fun i => ⟨f ⬝ₘ i.val, appM_mem h.1.1 i.property⟩)
    ⟨fun i j he => Subtype.ext (h.1.2 _ i.property _ j.property (congrArg Subtype.val he)),
      fun u => by
        obtain ⟨a,ha,e⟩ := h.2 _ u.property
        exact ⟨⟨a,ha⟩,Subtype.ext e⟩⟩

include wf in
theorem pullSpec_palette (hK : IsInfCardinalM K)
    (sub : E ⊆ₘ K) (fin : IsFiniteM E)
    (hs : GeneratedM (vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F))
      (def_vectorAdd _ _ _ (def_ratAdd F)) (atlas K (ratSetM F) (rat F 0))
      (vectors E (ratSetM F) (rat F 0)) S)
    (hf : IsBijM f (cardM E) E) :
    pullSpec (cardM E) f (ratSetM F) S ∈ₘ omegaPalette F := by
  have hn := isFiniteM_iff_cardM_mem_omegaM.mp fin
  have subN : cardM E ⊆ₘ omegaM M := omegaM_isOrdinal.1 _ hn
  have finN : IsFiniteM (cardM E) := ⟨cardM E,hn,cardEqM_refl _⟩
  letI : Fintype (members (cardM E)) := ((finite_absolute wf _).mp finN).fintype
  let e := (Fintype.equivFin (members (cardM E))).symm
  let d := e.trans (bijEquiv hf)
  have agree : ∀ i, (f ⬝ₘ enumIdx e i) = enumIdx d i := fun _ => rfl
  have sw := GeneratedM.sub hs wf
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  refine mem_omegaPalette.mpr ⟨_,atlas_space_mem subN finN,?_⟩
  exact (generated_equiv (had := def_vectorAdd _ _ _ (def_ratAdd F))
    (had' := def_vectorAdd _ _ _ (def_ratAdd F))
    (atlas_spaces F wf hω) (atlas_spaces F wf hK)
    wf (finitePresentation F wf e subN) (finitePresentation F wf d sub)
    (atlas_space_mem subN finN) (atlas_space_mem sub fin) rfl rfl
    (pullSpec_sub F wf e d agree sw) sw
    (pullSpec_decode F wf e d agree subN sub sw)).mpr hs

include wf in
theorem pullSpec_family {P : M} (hK : IsInfCardinalM K)
    (sub : ∀ p, p ∈ₘ P → fstM p ⊆ₘ K)
    (fin : ∀ p, p ∈ₘ P → IsFiniteM (fstM p))
    (hs : ∀ p, p ∈ₘ P →
      GeneratedM (vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F))
      (def_vectorAdd _ _ _ (def_ratAdd F)) (atlas K (ratSetM F) (rat F 0))
      (vectors (fstM p) (ratSetM F) (rat F 0)) (sndM p)) :
    ∀ p, p ∈ₘ P → ∀ f, IsBijM f (cardM (fstM p)) (fstM p) →
      pullSpec (cardM (fstM p)) f (ratSetM F) (sndM p) ∈ₘ omegaPalette F :=
  fun p hp _ hf => pullSpec_palette F wf hK (sub p hp) (fin p hp) (hs p hp) hf

#print axioms pullSpec_family
end E949.Enc.Colors
