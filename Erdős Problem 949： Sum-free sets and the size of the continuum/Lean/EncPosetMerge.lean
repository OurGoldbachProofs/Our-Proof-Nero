import EncPosetFamily
import Pairing949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {K : Data ι α} {A V p q : M} {P Q : Piece ι}

theorem RepPiece.reflect (hi : Function.Injective idx) (hr : Function.Injective rat)
    (hp : RepPiece idx rat p P) (hq : RepPiece idx rat p Q)
    (cp : Carried P.coords P.spectrum) (cq : Carried Q.coords Q.spectrum) : P = Q := by
  have pq := (hq.extends_iff hi hr hp).mp (ExtendsM.refl p)
  have qp := (hp.extends_iff hi hr hq).mp (ExtendsM.refl p)
  have coord := Set.Subset.antisymm pq.1 qp.1
  have spec : P.spectrum = Q.spectrum := by
    ext v
    exact ⟨fun h => (pq.2 v (cp v h)).mpr h, fun h => (qp.2 v (cq v h)).mpr h⟩
  cases P
  cases Q
  congr

/-- The two directions of the internal construction, recorded separately so
that the lifting of a new external common extension is explicit. -/
structure RealizesPieces (idx : ι → M) (rat : ℚ → M) (K : Data ι α) (A : M) : Prop where
  codes : ∀ p : M, p ∈ₘ A ↔ ∃ P, RepPiece idx rat p P ∧ Valid K P
  total : ∀ P, Valid K P → ∃ p, RepPiece idx rat p P

namespace RealizesPieces
variable (R : RealizesPieces idx rat K A)

include R

theorem lift (h : Valid K P) : ∃ p, p ∈ₘ A ∧ RepPiece idx rat p P := by
  obtain ⟨p,hp⟩ := R.total P h
  exact ⟨p,(R.codes p).mpr ⟨P,hp,h⟩,hp⟩

theorem bounded {B : M} (hm : ∀ i, idx i ∈ₘ B) (p : M) (hp : p ∈ₘ A) : fstM p ⊆ₘ B := by
  obtain ⟨_,rep,_⟩ := (R.codes p).mp hp
  exact rep.bounded hm

theorem finite (p : M) (hp : p ∈ₘ A) : IsFiniteM (fstM p) := by
  obtain ⟨_,rep,_⟩ := (R.codes p).mp hp
  exact rep.finite

theorem compat_iff (F : Family A V) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (pA : p ∈ₘ A) (qA : q ∈ₘ A)
    (hp : RepPiece idx rat p P) (hq : RepPiece idx rat q Q) :
    Forcing.compat F.poset p q ↔ Compatible K P Q := by
  constructor
  · rintro ⟨r,ra,rp,rq⟩
    obtain ⟨T,ht,valid⟩ := (R.codes r).mp ra
    exact ⟨T,valid,(ht.ple_iff F hi hr hp ra pA).mp rp,(ht.ple_iff F hi hr hq ra qA).mp rq⟩
  · rintro ⟨T,valid,tp,tq⟩
    obtain ⟨r,ra,ht⟩ := R.lift valid
    exact ⟨r,ra,(ht.ple_iff F hi hr hp ra pA).mpr tp,(ht.ple_iff F hi hr hq ra qA).mpr tq⟩

theorem merge_hit_iff (F : Family A V) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (pA : p ∈ₘ A) (qA : q ∈ₘ A)
    (hp : RepPiece idx rat p P) (hq : RepPiece idx rat q Q)
    {z : M} {v : ι → ℚ} (hz : members z = Graph idx rat v) :
    (∃ r : M, ple F.poset r p ∧ ple F.poset r q ∧ z ∈ₘ (spectrumMap A ⬝ₘ r)) ↔
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ v ∈ T.spectrum := by
  constructor
  · rintro ⟨r,rp,rq,hit⟩
    have ra := ple_mem_left F.poset rp
    obtain ⟨T,ht,valid⟩ := (R.codes r).mp ra
    rw [F.read_spectrum ra] at hit
    exact ⟨T,valid,(ht.ple_iff F hi hr hp ra pA).mp rp,(ht.ple_iff F hi hr hq ra qA).mp rq,
      (ht.mem_iff hi hr hz).mp hit⟩
  · rintro ⟨T,valid,tp,tq,hit⟩
    obtain ⟨r,ra,ht⟩ := R.lift valid
    refine ⟨r,(ht.ple_iff F hi hr hp ra pA).mpr tp,(ht.ple_iff F hi hr hq ra qA).mpr tq,?_⟩
    rw [F.read_spectrum ra]
    exact (ht.mem_iff hi hr hz).mpr hit

/-- The candidate choices in the ground model may be decoded pointwise.
The external conclusion asks for a single pair, not an internal enumeration
of all the decoded conditions. -/
theorem pairing (F : Family A V) (hi : Function.Injective idx) (hr : Function.Injective rat)
    {add : M → M → M} (law : ∀ x y : ι →₀ ℚ,
      add (encode idx rat x) (encode idx rat y) = encode idx rat (x+y))
    (merge : ∀ E : M, E ⊆ₘ V → CardEqM E V → ∀ f : M → M, DefFn1 M f →
      (∀ x : M, x ∈ₘ E → f x ∈ₘ A) →
      (∀ v : ι →₀ ℚ, encode idx rat v ∈ₘ E →
        ∃ P, RepPiece idx rat (f (encode idx rat v)) P ∧ Valid K P ∧
          (v : ι → ℚ) ∉ P.spectrum ∧ ((v+v : ι →₀ ℚ) : ι → ℚ) ∉ P.spectrum) →
      ∃ v w : ι →₀ ℚ, encode idx rat v ∈ₘ E ∧ encode idx rat w ∈ₘ E ∧
        ∃ P Q T, RepPiece idx rat (f (encode idx rat v)) P ∧
          RepPiece idx rat (f (encode idx rat w)) Q ∧ Valid K T ∧
          Extends T P ∧ Extends T Q ∧ ((v+w : ι →₀ ℚ) : ι → ℚ) ∈ T.spectrum) :
    Pairing F.poset V (spectrumMap A) add := by
  intro E sub eq f df good
  obtain ⟨v,w,hv,hw,P,Q,T,hp,hq,valid,tp,tq,hit⟩ :=
    merge E sub eq f df (fun x hx => (good x hx).1) (by
      intro v hv
      obtain ⟨fa,avoid,avoid2⟩ := good _ hv
      obtain ⟨P,rep,h⟩ := (R.codes _).mp fa
      rw [F.read_spectrum fa] at avoid avoid2
      rw [law] at avoid2
      exact ⟨P,rep,h,fun hv => avoid ((rep.mem_iff hi hr (members_encode idx rat v)).mpr hv),
        fun hv => avoid2 ((rep.mem_iff hi hr (members_encode idx rat (v+v))).mpr hv)⟩)
  refine ⟨_,hv,_,hw,?_⟩
  rw [law]
  exact (R.merge_hit_iff F hi hr (good _ hv).1 (good _ hw).1 hp hq
    (members_encode idx rat (v+w))).mpr ⟨T,valid,tp,tq,hit⟩

#print axioms compat_iff
#print axioms pairing
end RealizesPieces
end E949.Enc
