import HistoryInternalHit
import EncPosetMerge

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open E949.External E949.Enc
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {E A V : M} {f : M → M} {add : M → M → M}
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {K : Data ι α}
    {P : M → Piece ι} {v : M → ι → ℚ}

def HitsFamily (E : M) (f : M → M) (F : Family A V) (add : M → M → M) : Prop :=
  ∃ x : M, x ∈ₘ E ∧ ∃ y : M, y ∈ₘ E ∧ ∃ r : M,
    ple F.poset r (f x) ∧ ple F.poset r (f y) ∧ add x y ∈ₘ (spectrumMap A ⬝ₘ r)

theorem CandidateHit.lift (h : CandidateHit E K P v)
    (real : RealizesPieces idx rat K A) (F : Family A V)
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (memberships : ∀ x, x ∈ₘ E → f x ∈ₘ A)
    (pieces : ∀ x, x ∈ₘ E → RepPiece idx rat (f x) (P x))
    (values : ∀ x, x ∈ₘ E → ∃ u : ι →₀ ℚ, encode idx rat u = x ∧ (u : ι → ℚ) = v x)
    (law : ∀ u w : ι →₀ ℚ, add (encode idx rat u) (encode idx rat w) = encode idx rat (u+w)) :
    HitsFamily E f F add := by
  obtain ⟨x,y,hx,hy,T,valid,left,right,hit⟩ := h
  obtain ⟨u,eu,uv⟩ := values x hx
  obtain ⟨w,ew,wv⟩ := values y hy
  refine ⟨x,hx,y,hy,?_⟩
  have graph : members (add x y) = Graph idx rat (v x + v y) := by
    rw [← uv,← wv,← eu,← ew,law]
    exact members_encode idx rat (u+w)
  exact (real.merge_hit_iff F hi hr (memberships x hx) (memberships y hy)
    (pieces x hx) (pieces y hy) graph).mpr ⟨T,valid,left,right,hit⟩

variable {κ I R : M} {size group root top branch : M → M}
    {mark : M → M → M} {height closed : M → M}
    {coarse : M → M → M → M} {fine : M → M → M} {rank : M → M → M}
    {ord : α → M}
    (sys : System κ E I R size group root top branch mark height closed coarse fine)
    (read : ReadGroup K idx ord E branch height closed rank fine P v)
    {i z : M} {D : Finset ι}

include sys read in
theorem System.no_danger_of_no_hit
    (real : RealizesPieces idx rat K A) (F : Family A V)
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (memberships : ∀ x, x ∈ₘ E → f x ∈ₘ A)
    (pieces : ∀ x, x ∈ₘ E → RepPiece idx rat (f x) (P x))
    (values : ∀ x, x ∈ₘ E → ∃ u : ι →₀ ℚ, encode idx rat u = x ∧ (u : ι → ℚ) = v x)
    (law : ∀ u w : ι →₀ ℚ, add (encode idx rat u) (encode idx rat w) = encode idx rat (u+w))
    (strong : Prep.Strong κ (fun a b c => rank a b = c))
    (nohit : ¬ HitsFamily E f F add) (index : i ∈ₘ I) (hz : z ∈ₘ group i)
    (sub : (↑D : Set ι) ⊆ decoded idx R)
    (low : ord (E949.Ranked.rank K.ht K.pair D) ∈ₘ i) :
    ¬ RootDanger K (P z) (v z) (decoded idx (root i)) D :=
  sys.no_root_danger read strong
    (fun h => nohit (h.lift real F hi hr memberships pieces values law)) index hz sub low

#print axioms System.no_danger_of_no_hit
end E949.Double
