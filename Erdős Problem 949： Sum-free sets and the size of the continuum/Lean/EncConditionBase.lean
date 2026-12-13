import EncFrameDecode
import EncAddFrame
import EncGood
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.Restriction.Padding E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]
variable (F : CompleteOrderedFieldM M)

def frameUniverse (K O : M) := FrameDomain K O (vectors K (ratSetM F) (rat F 0))

theorem frame_sub {K O a : M} (ha : a ∈ₘ frameUniverse F K O) : fCoord a ⊆ₘ K := by
  obtain ⟨E,h,r,f,S,rfl,hE,_⟩ := mem_frameDomain.mp ha
  rw [fCoord_pack]
  exact (mem_finSubM.mp hE).1

theorem coded_sub (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K : M} {I : Type} [Fintype I] {lab : I → M} (inj : Function.Injective lab)
    (inK : ∀ i, lab i ∈ₘ K) {S : M} {T : Set (I → ℚ)}
    (spec : ∀ v : M, v ∈ₘ S ↔ ∃ x ∈ T, members v = Graph lab (rat F) x) :
    S ⊆ₘ vectors K (ratSetM F) (rat F 0) := by
  obtain ⟨E,_,e⟩ := finite_realize (Set.finite_range lab)
  intro v hv
  obtain ⟨x,_,eq⟩ := (spec v).mp hv
  obtain ⟨fin,sub,unq⟩ := vector_of_graph inj (rat_inj F) e.symm (rat_range F wf)
    (Set.toFinite _) eq
  apply mem_vectors.mpr
  refine ⟨fin,?_,unq⟩
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (sub _ hp)
  obtain ⟨i,rfl⟩ := (Set.ext_iff.mp e _).mp ha
  exact opairM_mem_prodM.mpr ⟨inK i,hb⟩

theorem encoded_condition (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O : M} (inf : Infinite (members K)) {ord : α → M} (ho : Set.range ord = members O)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (zero : ord ⊥ = emptyM M)
    {edge : M → M → Prop}
    (support : ∀ a b, edge a b → ∀ v, v ∈ₘ fSpec b → domM v ⊆ₘ fCoord b)
    (move : ∀ {a b : M} {X Y : Frame α}, a ∈ₘ frameUniverse F K O → b ∈ₘ frameUniverse F K O →
      FrameRep ord (rat F) a X → FrameRep ord (rat F) b Y →
      (edge a b ↔ fullMove X Y))
    (lift : ∀ {a : M} {X Y : Frame α}, a ∈ₘ frameUniverse F K O →
      FrameRep ord (rat F) a X → fullGood X → fullMove X Y →
      ∀ lab : Y.coord → M, Function.Injective lab → (∀ i, lab i ∈ₘ K) →
      ∃ S : M, ∀ v : M, v ∈ₘ S ↔ ∃ x ∈ Y.spectrum, members v = Graph lab (rat F) x)
    {a : M} {X : Frame α} (ha : a ∈ₘ frameUniverse F K O) (rep : FrameRep ord (rat F) a X) :
    Condition (frameUniverse F K O) edge
      (GoodM (vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F))) a ↔
      E949.Restriction.Condition Move Good (full X) := by
  refine frame_condition_iff wf (RepFrame ord (rat F)) ?_ ?_ ?_ ha ⟨rep⟩
  · rintro a X ha ⟨r⟩
    exact goodM_iff r lo zero (framePresentation F wf r (frame_sub F ha))
      (frameGraph F wf r (frame_sub F ha))
  · rintro a X ha ⟨r⟩ _ b hb step
    obtain ⟨Y,⟨t⟩⟩ := decodeFrame wf ho (rat_inj F) (rat_range F wf)
      (fun _ h => mem_vectors.mp h) hb (support a b step)
    exact ⟨Y,(move ha hb r t).mp step,⟨t⟩⟩
  · rintro a X ha ⟨r⟩ good Y step
    let emb := Infinite.natEmbedding (members K)
    let lab := fun i : Y.coord => (emb (Fintype.equivFin Y.coord i).val).val
    have inj : Function.Injective lab := by
      intro i j h
      exact (Fintype.equivFin Y.coord).injective (Fin.ext (emb.injective (Subtype.ext h)))
    have inK : ∀ i, lab i ∈ₘ K := fun i => (emb (Fintype.equivFin Y.coord i).val).property
    obtain ⟨S,spec⟩ := lift ha r good step lab inj inK
    obtain ⟨b,hb,_,t,_⟩ := encodeFrame (ord := ord)
      (fun i => (Set.ext_iff.mp ho _).mp ⟨i,rfl⟩) lab inj inK S
      (coded_sub F wf inj inK spec) spec
    exact ⟨b,hb,(move ha hb r t).mpr step,⟨t⟩⟩
#print axioms encoded_condition
end
end E949.Enc
