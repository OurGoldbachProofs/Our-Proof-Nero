import EncMove
import EncFrameDef
import IsoCode
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

open E949.Ranked
variable {ι κ : Type} [Fintype ι] [Fintype κ] {lab : ι → M} {rat : ℚ → M}
def CodedSpec (lab : ι → M) (rat : ℚ → M) (S : M) (T : Set (ι → ℚ)) :=
  ∀ v, v ∈ₘ S ↔ ∃ x ∈ T, members v = Graph lab rat x

variable {S R : M} {T U : Set (ι → ℚ)}
theorem CodedSpec.unique (h : CodedSpec lab rat S T) (h' : CodedSpec lab rat R T) : S = R :=
  extM fun v => (h v).trans (h' v).symm

theorem CodedSpec.ext_set (h : CodedSpec lab rat S T) (h' : CodedSpec lab rat S U)
    (hl : Function.Injective lab) (hr : Function.Injective rat) : T = U := by
  ext x
  obtain ⟨v,hv,_⟩ := graph_exists lab rat (x := x) (Set.toFinite _)
  have fn := graph_injective hl hr
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := (h' v).mp ((h v).mpr ⟨x,hx,hv⟩)
    rwa [fn (hv.symm.trans e)]
  · intro hx
    obtain ⟨y,hy,e⟩ := (h v).mp ((h' v).mpr ⟨x,hx,hv⟩)
    rwa [fn (hv.symm.trans e)]

theorem CodedSpec.union (h : CodedSpec lab rat S T) (h' : CodedSpec lab rat R U) :
    CodedSpec lab rat (S ∪ₘ R) (T ∪ U) := by
  intro v
  rw [mem_unionM,h v,h' v]
  simp only [Set.mem_union]
  aesop

theorem coded_pair {x y : ι → ℚ} {v w : M} (hv : members v = Graph lab rat x)
    (hw : members w = Graph lab rat y) : CodedSpec lab rat (pairM v w) {x,y} := by
  intro z
  rw [mem_pairM]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨_,Or.inl rfl,hv⟩
    · exact ⟨_,Or.inr rfl,hw⟩
  · rintro ⟨_,h,he⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact Or.inl (graph_unique lab rat he hv)
    · exact Or.inr (graph_unique lab rat he hw)

theorem CodedSpec.supports (h : CodedSpec lab rat S T) {v : M} (hv : v ∈ₘ S)
    {E : M} (hl : ∀ i, lab i ∈ₘ E) : domM v ⊆ₘ E := by
  intro p hp
  obtain ⟨q,hq⟩ := mem_domM.mp hp
  obtain ⟨x,_,e⟩ := (h v).mp hv
  obtain ⟨i,_,hi⟩ := (Set.ext_iff.mp e _).mp hq
  rw [(opairM_inj hi).1]
  exact hl _

def moveActiveM (S : M) := domM (sUnionM S)
theorem def_moveActiveM : DefFn1 M moveActiveM := defFn1_sUnionM.comp defFn1_domM

theorem CodedSpec.active (h : CodedSpec lab rat S T) (p : M) :
    p ∈ₘ moveActiveM S ↔ ∃ i ∈ E949.Ranked.active T, lab i = p := by
  rw [moveActiveM,mem_domM]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨v,hv,hp⟩ := mem_sUnionM.mp hq
    obtain ⟨x,hx,e⟩ := (h v).mp hv
    obtain ⟨i,hi,he⟩ := (Set.ext_iff.mp e _).mp hp
    exact ⟨i,mem_active.mpr ⟨x,hx,hi⟩,(opairM_inj he).1.symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨x,hx,ne⟩ := mem_active.mp hi
    obtain ⟨v,hv,_⟩ := graph_exists lab rat (x := x) (Set.toFinite _)
    exact ⟨_,mem_sUnionM.mpr ⟨v,(h v).mpr ⟨_,hx,hv⟩,(Set.ext_iff.mp hv _).mpr ⟨i,ne,rfl⟩⟩⟩

theorem CodedSpec.moved (h : CodedSpec lab rat S T) {f : M} {i : ι → κ}
    {lab' : κ → M} {send : (ι → ℚ) → κ → ℚ}
    (r : Relabels i send) (law : ∀ k, (f ⬝ₘ lab k) = lab' (i k)) :
    CodedSpec lab' rat (moveSpec f S) (send '' T) := moveSpec_graph r law h

#print axioms CodedSpec.active
end
end E949.Enc
