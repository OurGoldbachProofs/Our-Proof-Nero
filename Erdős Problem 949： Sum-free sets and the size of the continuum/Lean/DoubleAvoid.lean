import HistoryFamilyHit
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open E949.External E949.Enc
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {E A V : M} {f cond : M → M} {add : M → M → M}
    {ι : Type} {idx : ι → M} {rat : ℚ → M}
    {P : M → Piece ι} {v : M → ι → ℚ}

theorem avoid_spectrum (fam : Family A V)
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (law : ∀ u w : ι →₀ ℚ, add (encode idx rat u) (encode idx rat w) = encode idx rat (u+w))
    (good : ∀ x : M, x ∈ₘ E → f x ∈ₘ A ∧ ¬ x ∈ₘ (spectrumMap A ⬝ₘ f x) ∧
      ¬ add x x ∈ₘ (spectrumMap A ⬝ₘ f x))
    (ext : ∀ x, x ∈ₘ E → cond x ∈ₘ A ∧ ExtendsM (cond x) (f x) ∧ sndM (cond x) = sndM (f x))
    (pieces : ∀ x, x ∈ₘ E → RepPiece idx rat (cond x) (P x))
    (values : ∀ x, x ∈ₘ E → ∃ u : ι →₀ ℚ, encode idx rat u = x ∧ (u : ι → ℚ) = v x) :
    (∀ x, x ∈ₘ E → v x ∉ (P x).spectrum) ∧
    (∀ x, x ∈ₘ E → v x + v x ∉ (P x).spectrum) := by
  constructor
  · intro x hx h
    apply (good x hx).2.1
    rw [fam.read_spectrum (good x hx).1, ← (ext x hx).2.2]
    obtain ⟨u,eu,uv⟩ := values x hx
    have graph : members x = Graph idx rat (v x) := by
      rw [← uv,← eu]
      exact members_encode idx rat u
    exact ((pieces x hx).mem_iff hi hr graph).mpr h
  · intro x hx h
    apply (good x hx).2.2
    rw [fam.read_spectrum (good x hx).1, ← (ext x hx).2.2]
    obtain ⟨u,eu,uv⟩ := values x hx
    have graph : members (add x x) = Graph idx rat (v x + v x) := by
      rw [← uv,← eu,law]
      exact members_encode idx rat (u+u)
    exact ((pieces x hx).mem_iff hi hr graph).mpr h

theorem lift_back (fam : Family A V)
    (good : ∀ x : M, x ∈ₘ E → f x ∈ₘ A ∧ ¬ x ∈ₘ (spectrumMap A ⬝ₘ f x) ∧
      ¬ add x x ∈ₘ (spectrumMap A ⬝ₘ f x))
    (ext : ∀ x, x ∈ₘ E → cond x ∈ₘ A ∧ ExtendsM (cond x) (f x) ∧ sndM (cond x) = sndM (f x))
    (hit : HitsFamily E cond fam add) : HitsFamily E f fam add := by
  obtain ⟨x,hx,y,hy,r,rx,ry,h⟩ := hit
  have below : ∀ z, z ∈ₘ E → ple fam.poset r (cond z) → ple fam.poset r (f z) := by
    intro z hz p
    exact fam.poset.trans _ _ _ p ((fam.ple_iff (ext z hz).1 (good z hz).1).mpr (ext z hz).2.1)
  exact ⟨x,hx,y,hy,r,below x hx rx,below y hy ry,h⟩

#print axioms avoid_spectrum
#print axioms lift_back
end E949.Double
