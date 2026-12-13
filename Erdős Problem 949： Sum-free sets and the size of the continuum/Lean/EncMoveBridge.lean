import EncMoveRule
import EncDangerAbs
import EncBranchAbs
import EncBranchTable
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

open E949.History E949.Ranked
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b l r : M} {X Y : Frame α}

theorem CodedSpec.push_exists {ι κ : Type} [Fintype ι] {lab : ι → M}
    {S : M} {T : Set (ι → ℚ)} (hs : CodedSpec lab rat S T)
    (hl : Function.Injective lab) (k : κ → M) {i : ι → κ} {send : (ι → ℚ) → κ → ℚ}
    (h : Relabels i send) : ∃ U, CodedSpec k rat U (send '' T) := by
  obtain ⟨f,_,hf⟩ := finite_realize
    (Set.finite_range (fun j => opairM (lab j) (k (i j))))
  have fmem : ∀ z, z ∈ₘ f ↔ ∃ j, opairM (lab j) (k (i j)) = z := Set.ext_iff.mp hf
  obtain ⟨A,_,ha⟩ := finite_realize (Set.finite_range lab)
  obtain ⟨B,_,hb⟩ := finite_realize (Set.finite_range (fun j => k (i j)))
  have fn : IsFuncM f A B := by
    constructor
    · intro z hz
      obtain ⟨j,rfl⟩ := (fmem _).mp hz
      exact opairM_mem_prodM.mpr ⟨(Set.ext_iff.mp ha _).mpr ⟨j,rfl⟩,(Set.ext_iff.mp hb _).mpr ⟨j,rfl⟩⟩
    · intro z hz
      obtain ⟨j,rfl⟩ := (Set.ext_iff.mp ha _).mp hz
      refine ⟨_,(Set.ext_iff.mp hb _).mpr ⟨j,rfl⟩,(fmem _).mpr ⟨j,rfl⟩,?_⟩
      intro u hu
      obtain ⟨w,hw⟩ := (fmem _).mp hu
      obtain rfl := hl (opairM_inj hw).1
      exact (opairM_inj hw).2.symm
  exact ⟨moveSpec f S,moveSpec_graph h (fun j => appM_eq_of_mem fn ((fmem _).mpr ⟨j,rfl⟩)) hs⟩

theorem moveM_spectrum (A : FrameRep ord rat a X) (lab : Y.coord → M)
    (step : fullMove X Y) : ∃ S, CodedSpec lab rat S Y.spectrum := by
  obtain ⟨φ,ψ,L,R,hl,hr,_,_,_,kind⟩ := step
  have hs : CodedSpec A.lab rat (fSpec a) X.spectrum := A.spec
  obtain ⟨s,ls⟩ := hs.push_exists A.inj lab hl
  obtain ⟨t,rs⟩ := hs.push_exists A.inj lab hr
  rcases kind with ⟨_,spec⟩ | ⟨p,j,D,_,_,_,spec⟩
  · exact ⟨_,show CodedSpec lab rat (s ∪ₘ t) Y.spectrum from spec.symm ▸ ls.union rs⟩
  · obtain ⟨v,hv,_⟩ := graph_exists lab rat (x := L p + R p) (Set.toFinite _)
    obtain ⟨w,hw,_⟩ := graph_exists lab rat (x := -(L p + R p)) (Set.toFinite _)
    refine ⟨(s ∪ₘ t) ∪ₘ pairM v w,?_⟩
    change Y.spectrum = _ at spec
    rw [spec]
    exact (ls.union rs).union (coded_pair hv hw)

theorem coded_image {ι : Type} {lab : ι → M} {D : Set (ι → ℚ)} {U : M}
    (A : Iso.Presentation M (ι → ℚ)) (rep : ∀ x, members (A.e x) = Graph lab rat x)
    (hu : members U = A.e '' D) : CodedSpec lab rat U D := by
  intro v
  rw [show v ∈ₘ U ↔ v ∈ A.e '' D from Set.ext_iff.mp hu v]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rep _⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,graph_unique lab rat (rep x) e⟩

theorem graph_zero {ι : Type} {lab : ι → M}
    (B : Iso.Presentation M (ι → ℚ)) (rep : ∀ x, members (B.e x) = Graph lab rat x) :
    B.e 0 = emptyM M := by
  apply extM
  intro p
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := (Set.ext_iff.mp (rep 0) p).mp h
    exact (hi rfl).elim
  · exact fun h => (notMem_emptyM p h).elim

#print axioms moveM_spectrum
end
end E949.Enc
