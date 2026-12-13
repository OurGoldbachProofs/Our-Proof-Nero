import EncAddSpace
import EncFrame
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {K E : M} [Fintype ι] (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M)))

noncomputable def coordEncode (idx : ι → M) (x : (ι → ℚ)) :=
  encode idx (rat F) (Finsupp.equivFunOnFinite.symm x)

theorem coordGraph (idx : ι → M) (x : (ι → ℚ)) :
    members (coordEncode F idx x) = Graph idx (rat F) x := by
  unfold coordEncode
  rw [members_encode]
  exact congrArg _ (Finsupp.equivFunOnFinite.apply_symm_apply x)

noncomputable def coordPresentation (wf : WellFounded (L_ZFC.Mem (M := M)))
    (idx : ι → M) (hi : Function.Injective idx) (ki : Set.range idx = members E) (sub : E ⊆ₘ K) : Iso.Presentation M (ι → ℚ) where
  U := vectors E (ratSetM F) (rat F 0)
  e := coordEncode F idx
  inj := (encode_injective hi (rat_inj F)).comp Finsupp.equivFunOnFinite.symm.injective
  rep v := by
    rw [vectors_iff wf hi (rat_inj F) ki (rat_range F wf)]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Finsupp.equivFunOnFinite x,by rw [coordEncode,Equiv.symm_apply_apply]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  add := vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)
  definable := def_vectorAdd _ _ _ _
  law x y := by
    rw [add_local sub ki _ (show ratAdd F (rat F 0) (rat F 0) = rat F 0 by
      rw [rat_add,zero_add]) (coordGraph F idx x) (coordGraph F idx y)]
    exact graph_unique idx (rat F)
      (vectorAdd_graph ki (rat_range F wf) hi (rat_inj F)
        (def_ratAdd F) (rat_add F) (coordGraph F idx x) (coordGraph F idx y))
      (coordGraph F idx (x+y))

include wf in
theorem coordScale (idx : ι → M) (hi : Function.Injective idx) (ki : Set.range idx = members E) (sub : E ⊆ₘ K)
    (a : ℚ) (x : (ι → ℚ)) :
    vectorScale K (ratSetM F) (rat F 0) (def_ratMul F) (rat F a) (coordEncode F idx x) =
      coordEncode F idx (a • x) := by
  rw [scale_local sub ki _ (show ratMul F (rat F a) (rat F 0) = rat F 0 by
    rw [rat_mul,mul_zero]) (coordGraph F idx x)]
  exact graph_unique idx (rat F)
    (vectorScale_graph ki (rat_range F wf) hi (rat_inj F)
      (def_ratMul F) (rat_mul F) a (coordGraph F idx x))
    (coordGraph F idx (a • x))


open E949.Restriction.Padding
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {a : M} {X : Frame α}

theorem FrameRep.lab_range {r : ℚ → M} (rep : FrameRep ord r a X) :
    Set.range rep.lab = members (fCoord a) :=
  Set.ext fun i => (rep.coord i).symm

noncomputable def framePresentation (wf : WellFounded (L_ZFC.Mem (M := M)))
    (r : FrameRep ord (rat F) a X) (sub : fCoord a ⊆ₘ K) :
    Iso.Presentation M (X.coord → ℚ) :=
  coordPresentation F wf r.lab r.inj r.lab_range sub

theorem frameGraph (r : FrameRep ord (rat F) a X) (sub : fCoord a ⊆ₘ K)
    (x : X.coord → ℚ) :
    members ((framePresentation F wf r sub).e x) = Graph r.lab (rat F) x :=
  coordGraph F r.lab x

theorem frameSpec (r : FrameRep ord (rat F) a X) (sub : fCoord a ⊆ₘ K)
    (x : X.coord → ℚ) :
    (framePresentation F wf r sub).e x ∈ₘ fSpec a ↔ x ∈ X.spectrum := by
  rw [r.spec,frameGraph]
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (graph_injective r.inj (rat_inj F) eq).symm ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem frameSpec_sub (r : FrameRep ord (rat F) a X) (sub : fCoord a ⊆ₘ K) :
    fSpec a ⊆ₘ (framePresentation F wf r sub).U := by
  intro v hv
  obtain ⟨x,_,he⟩ := (r.spec _).mp hv
  exact ((framePresentation F wf r sub).rep v).mpr
    ⟨x,graph_unique r.lab _ (frameGraph F wf r sub x) he⟩

theorem frameScale (r : FrameRep ord (rat F) a X) (sub : fCoord a ⊆ₘ K)
    (q : ℚ) (x : X.coord → ℚ) :
    vectorScale K (ratSetM F) (rat F 0) (def_ratMul F) (rat F q)
      ((framePresentation F wf r sub).e x) = (framePresentation F wf r sub).e (q • x) :=
  coordScale F wf r.lab r.inj r.lab_range sub q x

#print axioms framePresentation
#print axioms frameSpec
#print axioms frameScale
end E949.Enc
