import EncAddSpace
import HistorySyntax
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {K E : M} {n : ℕ} (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M)))

def enumIdx (e : Fin n ≃ members E) (i : Fin n) : M := (e i).val

theorem enum_inj (e : Fin n ≃ members E) : Function.Injective (enumIdx e) :=
  fun _ _ eq => e.injective (Subtype.ext eq)

theorem enum_range (e : Fin n ≃ members E) : Set.range (enumIdx e) = members E := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro ha
    exact ⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩

noncomputable def finiteEncode (e : Fin n ≃ members E) (x : Syntax949.Space n) :=
  encode (enumIdx e) (rat F) (Finsupp.equivFunOnFinite.symm x)

theorem finiteGraph (e : Fin n ≃ members E) (x : Syntax949.Space n) :
    members (finiteEncode F e x) = Graph (enumIdx e) (rat F) x := by
  unfold finiteEncode
  rw [members_encode]
  exact congrArg _ (Finsupp.equivFunOnFinite.apply_symm_apply x)

noncomputable def finitePresentation (wf : WellFounded (L_ZFC.Mem (M := M)))
    (e : Fin n ≃ members E) (sub : E ⊆ₘ K) : Iso.Presentation M (Syntax949.Space n) where
  U := vectors E (ratSetM F) (rat F 0)
  e := finiteEncode F e
  inj := (encode_injective (enum_inj e) (rat_inj F)).comp Finsupp.equivFunOnFinite.symm.injective
  rep v := by
    rw [vectors_iff wf (enum_inj e) (rat_inj F) (enum_range e) (rat_range F wf)]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Finsupp.equivFunOnFinite x,by rw [finiteEncode,Equiv.symm_apply_apply]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  add := vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)
  definable := def_vectorAdd _ _ _ _
  law x y := by
    rw [add_local sub (enum_range e) _ (show ratAdd F (rat F 0) (rat F 0) = rat F 0 by
      rw [rat_add,zero_add]) (finiteGraph F e x) (finiteGraph F e y)]
    exact graph_unique (enumIdx e) (rat F)
      (vectorAdd_graph (enum_range e) (rat_range F wf) (enum_inj e) (rat_inj F)
        (def_ratAdd F) (rat_add F) (finiteGraph F e x) (finiteGraph F e y))
      (finiteGraph F e (x+y))

include wf in
theorem finiteScale (e : Fin n ≃ members E) (sub : E ⊆ₘ K)
    (a : ℚ) (x : Syntax949.Space n) :
    vectorScale K (ratSetM F) (rat F 0) (def_ratMul F) (rat F a) (finiteEncode F e x) =
      finiteEncode F e (a • x) := by
  rw [scale_local sub (enum_range e) _ (show ratMul F (rat F a) (rat F 0) = rat F 0 by
    rw [rat_mul,mul_zero]) (finiteGraph F e x)]
  exact graph_unique (enumIdx e) (rat F)
    (vectorScale_graph (enum_range e) (rat_range F wf) (enum_inj e) (rat_inj F)
      (def_ratMul F) (rat_mul F) a (finiteGraph F e x))
    (finiteGraph F e (a • x))

#print axioms finitePresentation
#print axioms finiteScale
end E949.Enc
