import EncCCC
import IsoNegative
import DoubleClosed
import EncVectorCard


open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc
open E949.External Colors
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι : Type} (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ A V : M} (hk : IsInfCardinalM κ)
    (g : FrameInputs M) (data : Data ι (Level M)) {idx : ι → M}
    (hi : Function.Injective idx) (ki : Set.range idx = members κ)
    (ht : ∀ i, g.ht (idx i) = (data.ht i).val)
    (pr : ∀ i j, g.pair (idx i) (idx j) = (data.pair i j).val)
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ data.closure i j)
    (pos : ∀ i, ⊥ < data.ht i)
    (reg : IsRegularCardM (succCardM (omegaM M)))
    (strong : Prep.Strong κ (fun a b c => g.pair a b = c))
    (count : ∀ a, a ∈ₘ κ → ∀ b, b ∈ₘ κ → a ≠ b →
      ∃ B : M, CardLeM B (omegaM M) ∧ ∀ z, z ∈ₘ κ → g.cl a b z → z ∈ₘ B)

include wf hk hi ki ht pr cl pos reg strong count

theorem main_negative [Countable M]
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (power : CardLeM (funsM (omegaM M) κ) κ)
    (pair : ∀ A : M, RealizesPieces idx (rat F) data A →
      ∀ H : Family A (vectors κ (ratSetM F) (rat F 0)),
      Pairing H.poset (vectors κ (ratSetM F) (rat F 0)) (spectrumMap A)
        (vectorAdd κ (ratSetM F) (rat F 0) (def_ratAdd F))) :
    Consistent (insert sentence949.not ZFC) := by
  have ho : Set.range (Level.val (M := M)) = members (succCardM (omegaM M)) :=
    Set.ext fun x => (Level.range x).symm
  obtain ⟨A,R,H⟩ := main_order F wf hk g data hi ki ho (fun _ _ => Iff.rfl)
    Level.bot_val ht pr cl
  have bound : ∀ i, idx i ∈ₘ κ := fun i => (Set.ext_iff.mp ki _).mp ⟨i,rfl⟩
  have ccc := main_cc F wf hk g data hi ki ht pr cl pos reg strong (Double.closed κ g.dcl)
    (Double.covers κ g.dcl hi bound (closure := data.closure)
      (fun i j _ z h => (cl i j z).mpr h)) (Double.cc κ g.dcl count) R H
  let B := presentation F wf idx hi ki
  refine negative_spectrum wf B H.poset H.top H.spectrum_func H.spectrum_sub H.spectrum_mono
    (coded_free H hi (rat_inj F) R.codes (add := B.add) B.law) (pair A R H)
    ccc hk (vectors_card F hk) limit (RealizesPieces.card_bound F wf R hi ki hk)
    power g.dpair ?_ ?_
  · intro x hx y hy _
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp ki x).mpr hx
    obtain ⟨j,rfl⟩ := (Set.ext_iff.mp ki y).mpr hy
    rw [pr]
    exact (data.pair i j).mem
  · intro d hd f hf fin disj
    obtain ⟨i,hi,j,hj,lt,above⟩ := strong d hd f hf fin disj
    refine ⟨i,hi,j,hj,lt,?_⟩
    intro x hx y hy
    obtain ⟨c,_,eq,above'⟩ := above x hx y hy
    exact eq.symm ▸ above'

#print axioms main_negative
end E949.Enc
