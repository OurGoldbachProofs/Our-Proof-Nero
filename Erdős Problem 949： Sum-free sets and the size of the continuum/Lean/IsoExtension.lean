import Iso949
import IsoLift
import Combined949
import Erdos1127.Internal.RealModel
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    (A : Presentation N X) (ℙ : ForcingPoset N) {G : Set N} (hG : IsGenericFilter ℙ G)

/-- The additive isomorphism is constructed in the extension, so the
target field includes all reals added by the forcing. -/
theorem identify_extension (wf : WellFounded (L_ZFC.Mem (M := N)))
    (F : CompleteOrderedFieldM (ForcingExt ℙ hG))
    (eq : CardEqM (embedG ℙ hG A.U) F.R) :
    ∃ e : ForcingExt ℙ hG,
      IsBijM e (embedG ℙ hG A.U) F.R ∧
      ∀ x, x ∈ₘ A.U → ∀ y, y ∈ₘ A.U →
        (e ⬝ₘ embedG ℙ hG (A.add x y)) =
          (F.add ⬝ₘ opairM (e ⬝ₘ embedG ℙ hG x) (e ⬝ₘ embedG ℙ hG y)) := by
  let B := A.lift ℙ hG
  have cb : CardEqM B.U F.R := eq
  obtain ⟨e,iso,law⟩ := identify B (extension_wf ℙ hG wf) F cb
  refine ⟨e,iso,?_⟩
  intro x hx y hy
  obtain ⟨a,rfl⟩ := (A.rep x).mp hx
  obtain ⟨b,rfl⟩ := (A.rep y).mp hy
  rw [A.law]
  have h := law _ (B.mem a) _ (B.mem b)
  rw [B.law] at h
  exact h

#print axioms identify_extension
end E949.Iso
