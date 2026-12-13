import EncPosetPiece
import HistoryEmpty
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External E949.Restriction E949.Restriction.Padding E949.History
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {K : Data ι α} {A V p : M} {P : Piece ι}

def emptyPiece (ι : Type) : Piece ι := ⟨∅,Set.finite_empty,∅⟩

theorem empty_valid (K : Data ι α) : Valid K (emptyPiece ι) := by
  have spec : (frame K (emptyPiece ι)).spectrum = ∅ := Set.image_empty _
  refine ⟨fun _ h => h.elim,?_,empty_condition (by exact spec)⟩
  letI := (frame K (emptyPiece ι)).finite
  refine ⟨_,(Fintype.equivFin (frame K (emptyPiece ι)).coord).symm,?_⟩
  rw [spec,Set.image_empty]
  simpa using Syntax949.finite (∅ : Finset (Syntax949.Space
    (Fintype.card (frame K (emptyPiece ι)).coord)))

theorem empty_rep (idx : ι → M) (rat : ℚ → M) :
    RepPiece idx rat (opairM (emptyM M) (emptyM M)) (emptyPiece ι) := by
  rw [RepPiece,fstM_opairM,sndM_opairM]
  refine ⟨rfl,?_,?_⟩
  · change members (emptyM M) = idx '' (∅ : Set ι)
    rw [Set.image_empty]
    exact Set.eq_empty_of_forall_notMem fun i => notMem_emptyM i
  · intro x
    exact ⟨fun h => (notMem_emptyM _ h).elim,fun ⟨_,h,_⟩ => h.elim⟩

theorem valid_free (h : Valid K P) {v w : ι → ℚ}
    (hv : v ∈ P.spectrum) (hw : w ∈ P.spectrum) : v+w ∉ P.spectrum := by
  intro hh
  have hf := h.2.2.initial.2.1
  exact hf (pull Subtype.val v) ⟨v,hv,rfl⟩ (pull Subtype.val w) ⟨w,hw,rfl⟩
    ⟨v+w,hh,rfl⟩

theorem valid_nonzero (h : Valid K P) : (0 : ι → ℚ) ∉ P.spectrum := by
  intro hz
  exact valid_free h hz hz (by rwa [zero_add])

theorem RepPiece.finite (rep : RepPiece idx rat p P) : IsFiniteM (fstM p) := by
  obtain ⟨z,hz,h⟩ := finite_realize (P.finite.image idx)
  have eq : z = fstM p := extM fun i => Set.ext_iff.mp (h.trans rep.2.1.symm) i
  exact eq ▸ hz

theorem RepPiece.bounded {R : M} (hi : ∀ i, idx i ∈ₘ R)
    (rep : RepPiece idx rat p P) : fstM p ⊆ₘ R := by
  intro a ha
  change a ∈ members (fstM p) at ha
  rw [rep.2.1] at ha
  obtain ⟨i,_,rfl⟩ := ha
  exact hi i

theorem RepPiece.decode (rep : RepPiece idx rat p P) (c : Carried P.coords P.spectrum)
    {x : M} (hx : x ∈ₘ sndM p) :
    ∃ v : ι →₀ ℚ, (v : ι → ℚ) ∈ P.spectrum ∧ encode idx rat v = x := by
  obtain ⟨v,hv,he⟩ := (rep.2.2 x).mp hx
  have fin : {i | v i ≠ 0}.Finite := P.finite.subset fun i hi => by
    by_contra hn
    exact hi (c v hv i hn)
  let w := Finsupp.ofSupportFinite v fin
  exact ⟨w,hv,graph_unique idx rat (members_encode idx rat w) he⟩

theorem coded_family (hi : Function.Injective idx)
    (all : ∀ v : ι →₀ ℚ, encode idx rat v ∈ₘ V)
    (codes : ∀ p, p ∈ₘ A ↔ ∃ P, RepPiece idx rat p P ∧ Valid K P) : Family A V where
  top := (codes _).mpr ⟨_,empty_rep idx rat,empty_valid K⟩
  sub p hp x hx := by
    obtain ⟨P,rep,h⟩ := (codes p).mp hp
    obtain ⟨v,_,rfl⟩ := rep.decode h.1 hx
    exact all v
  carry p hp := by
    obtain ⟨P,rep,h⟩ := (codes p).mp hp
    exact rep.carry hi h.1
  nonzero p hp := by
    obtain ⟨P,rep,h⟩ := (codes p).mp hp
    exact rep.nonzero hi (valid_nonzero h)

theorem coded_free (F : Family A V) (hi : Function.Injective idx) (hr : Function.Injective rat)
    (codes : ∀ p, p ∈ₘ A ↔ ∃ P, RepPiece idx rat p P ∧ Valid K P)
    {add : M → M → M} (law : ∀ x y : ι →₀ ℚ,
      add (encode idx rat x) (encode idx rat y) = encode idx rat (x+y))
    (p : M) (hp : p ∈ₘ F.poset.P) :
    ∀ x : M, x ∈ₘ (spectrumMap A ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (spectrumMap A ⬝ₘ p) → ¬ add x y ∈ₘ (spectrumMap A ⬝ₘ p) := by
  obtain ⟨P,rep,h⟩ := (codes p).mp hp
  rw [F.read_spectrum hp]
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := rep.decode h.1 hx
  obtain ⟨w,hw,rfl⟩ := rep.decode h.1 hy
  rw [law,rep.mem_iff hi hr (members_encode idx rat (v+w))]
  exact valid_free h hv hw

#print axioms coded_family
#print axioms coded_free
end E949.Enc
