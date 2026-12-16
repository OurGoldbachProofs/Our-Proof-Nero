import Q473Plus.Exact.ActualGenerators
import Q473Plus.Exact.ComponentOperators
import Q473Plus.Exact.FixedSupport
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
variable (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    [LieAlgebra.IsSemisimple ℚ_[p] T]
local notation "Idx" => SimpleIndex ℚ_[p] T
variable [Fintype (SimpleIndex ℚ_[p] T)]
variable {B K J : Type} (f : K → N → ℚ_[p]) (w : B → J → T)
theorem phase_common [DecidableEq (Option Idx)]
    (full : ∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤)
    (s t : B) (j : K ⊕ (J × N)) (i : Option Idx) :
    isolate i (phaseVectors P T f w t j i) ∈
      Submodule.span ℚ_[p] (Set.range (phaseVectors P T f w s)) := by
  let b := fun l : N => P (integralInclusion (Pi.single l 1))
  let ev := componentEval (phaseBlock P T) b
  let M := Submodule.span ℚ_[p] (Set.range (phaseVectors P T f w s))
  cases j with
  | inl k =>
    have h := fixed_separation (fun k => phaseVectors P T f w s (.inl k))
      (fun k => ⟨none,fun l hl => by cases l <;> simp_all [phaseVectors]⟩) k i
    exact Submodule.span_mono (show Set.range (fun k => phaseVectors P T f w s (.inl k)) ⊆
      Set.range (phaseVectors P T f w s) by rintro _ ⟨a,rfl⟩;exact ⟨.inl a,rfl⟩) h
  | inr a =>
    let g := LinearMap.pi (ev a.2)
    have sub : Submodule.span ℚ_[p] (Set.range (w s)) ≤ M.comap g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span ⟨.inr (k,a.2),rfl⟩
    rw [full] at sub
    have h := sub (show phaseProject P T i (w t a.1) ∈ (⊤ : Submodule ℚ_[p] T) from trivial)
    have eq : isolate i (phaseVectors P T f w t (.inr a) i) = g (phaseProject P T i (w t a.1)) := by
      funext l
      exact (component_projection (phaseBlock P T) b (phaseProject P T)
        (phase_orth P T) a.2 i l (w t a.1)).symm
    rw [eq]
    exact h
end Q473Plus.Exact
