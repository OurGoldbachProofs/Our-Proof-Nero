import ClearHigh
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
open External Enc
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {ι : Type} {idx : ι → M} {rat : ℚ → M}
  {K : External.Data ι (Level M)} {A V κ : M}
local notation "ω₁" => succCardM (omegaM M)

theorem encoded_cc (wf : WellFounded (L_ZFC.Mem (M := M)))
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (ki : ∀ i, idx i ∈ₘ κ) (R : RealizesPieces idx rat K A) (F : Family A V)
    (reg : IsRegularCardM (succCardM (omegaM M)))
    {rank : M → M → M} (strong : Prep.Strong κ (fun a b c => rank a b = c))
    (pair : ∀ a b, rank (idx a) (idx b) = (K.pair a b).val)
    (forbidden palette : M → M) (color : M → M → M)
    (covers : ∀ r, IsFiniteM r → ∀ i j, idx i ∈ₘ r → idx j ∈ₘ r → i ≠ j →
      ∀ z ∈ K.closure i j, idx z ∈ₘ forbidden r)
    (sf : ∀ r, IsFiniteM r → CardLeM (forbidden r) (omegaM M))
    (sp : ∀ r, IsFiniteM r → CardLeM (palette r) (omegaM M))
    (hc : ∀ r, IsFiniteM r → DefFn1 M (color r))
    (maps : ∀ r, IsFiniteM r → ∀ p, p ∈ₘ A → r ⊆ₘ fstM p →
      (fstM p ∩ₘ forbidden r) ⊆ₘ r → color r p ∈ₘ palette r)
    (mirror : ∀ p q, p ∈ₘ A → q ∈ₘ A → ∀ P Q, RepPiece idx rat p P → RepPiece idx rat q Q →
      Valid K P → Valid K Q → ∀ r, fstM p ∩ₘ fstM q = r → color r p = color r q →
      ∃ f send, Mirror K P Q f send) : IsKappaCCM F.poset ω₁ := by
  classical
  have exists_bound : ∀ r, ∃ d : Level M, IsFiniteM r → ∀ i, idx i ∈ₘ r → K.ht i ≤ d := by
    intro r
    by_cases h : IsFiniteM r
    · have fin := ((finite_absolute wf r).mp h).preimage hi.injOn
      exact ⟨fin.toFinset.sup K.ht,fun _ i h => Finset.le_sup (f := K.ht) (fin.mem_toFinset.mpr h)⟩
    · exact ⟨⊥,fun a => (h a).elim⟩
  choose d bd using exists_bound
  have unc : omegaM M ∈ₘ ω₁ := (succCardM_spec omegaM_isCardinal).2.2.1
  have small : ∀ X : M, CardLeM X (omegaM M) → ¬ CardLeM ω₁ X :=
    fun _ a b => not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans b a)
  refine cc_from_matrix F.poset reg unc defFn1_fstM κ (R.bounded ki) R.finite
    forbidden palette color (fun r hr => small _ (sf r hr)) (fun r hr => small _ (sp r hr))
    hc maps _ strong (fun r => (d r).val) (fun r _ => (d r).mem) ?_
  intro p q pa qa r eq left right same cross
  obtain ⟨P,rp,vp⟩ := (R.codes _).mp pa
  obtain ⟨Q,rq,vq⟩ := (R.codes _).mp qa
  have fr : IsFiniteM r := by
    rw [← eq]
    exact isFiniteM_of_subM (fun _ h => (mem_interM.mp h).1) rp.finite
  obtain ⟨f,send,m⟩ := mirror p q pa qa P Q rp rq vp vq r eq same
  obtain ⟨cl,h⟩ := clear_high hi rp rq eq pair
    (fun i h => (Level.le_iff _ _).mp (bd r fr i h)) (covers r fr) left right cross
  exact (R.compat_iff F hi hr pa qa rp rq).mpr (m.compatible vp vq cl h)
#print axioms encoded_cc
end E949
