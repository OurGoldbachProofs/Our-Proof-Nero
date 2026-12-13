import EncPosetFrame
import EncConditionBase
import EncRealize

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.External E949.Restriction E949.Restriction.Padding E949.History

variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type}
    [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O : M} (hk : IsInfCardinalM K)
    (g : FrameInputs M) (data : Data ι α) {idx : ι → M} {ord : α → M}
    (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (ho : Set.range ord = members O)
    (ht : ∀ i, g.ht (idx i) = ord (data.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (data.pair i j))
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ data.closure i j)

include wf hk hi ki ho ht pr cl in
theorem main_of_condition {check : M → Prop} (d : Def1 M check)
    (test : ∀ {a : M} {X : Frame α}, a ∈ₘ frameUniverse F K O →
      FrameRep ord (rat F) a X →
      (check a ↔ Restriction.Condition Move Good (full X))) :
    ∃ A : M, RealizesPieces idx (rat F) data A ∧
      Family A (vectors K (ratSetM F) (rat F 0)) := by
  have dt : Def2 M (fun E S => check (g.asFrame E S)) := by
    apply curry₂
    exact Def1.comp_fn (defFn1_fstM.comp2 defFn1_sndM g.def_asFrame) d
  have r : RealizesPieces idx (rat F) data (pieces F K dt) := by
    apply realizes F wf dt data hi ki hk
    intro E S fin small P car rep
    have sub : E ⊆ₘ K := (mem_finSubM.mp fin).1
    have subV : S ⊆ₘ vectors K (ratSetM F) (rat F 0) :=
      fun x hx => ((vectors_domain _ _ sub).mp (small x hx)).1
    have mem : ∀ i, i ∈ₘ E → ∃ j, idx j = i := by
      intro i h
      exact (Set.ext_iff.mp ki i).mpr (sub i h)
    have present : g.asFrame E S ∈ₘ frameUniverse F K O := by
      apply g.mem_domain fin subV
      · intro i h
        obtain ⟨j,rfl⟩ := mem i h
        exact (Set.ext_iff.mp ho _).mp ⟨data.ht j,(ht j).symm⟩
      · intro i h j h'
        obtain ⟨u,rfl⟩ := mem i h
        obtain ⟨v,rfl⟩ := mem j h'
        exact (Set.ext_iff.mp ho _).mp ⟨data.pair u v,(pr u v).symm⟩
    exact test present (g.piece_rep hi rep car ht pr cl)
  refine ⟨_,r,coded_family hi ?_ r.codes⟩
  intro v
  exact (vectors_iff wf hi (rat_inj F) ki (rat_range F wf) _).mpr ⟨v,rfl⟩

#print axioms main_of_condition
end E949.Enc
