import Q484.Rank.ExpGerm
import Q484.Geometry.CompleteParameters

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

attribute [local instance] AbelianVariety.ambientTopology

theorem expGerm_represent (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {ρ : Type} [Fintype ρ] (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (hd : ∀ C : A.parameters ρ, DifferentiableAt ℚ_[p] (padicValues A p C ∘ exp) 0)
    (a : Lie.localRing A.variety A.origin) :
    ∃ f : (ρ → ℚ_[p]) → ℚ_[p], (↑f : Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p]) =
      expGerm A p exp he h0 a ∧ DifferentiableAt ℚ_[p] f 0 := by
  cases isEmpty_or_nonempty ρ with
  | inl h =>
    induction expGerm A p exp he h0 a using Germ.inductionOn with
    | _ f =>
      refine ⟨fun _ => f 0, Germ.coe_eq.mpr ?_, differentiableAt_const _⟩
      exact Eventually.of_forall fun v => congrArg f (Subsingleton.elim 0 v)
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨C, hC⟩ := chart_of_germs A.variety A.origin (fun _ : ρ => a)
    refine ⟨fun v => padicValues A p C (exp v) i, ?_, differentiableAt_pi.mp (hd C) i⟩
    exact (expGerm_section A p exp he h0 C i).symm.trans
      (congrArg (expGerm A p exp he h0) (hC i))

end Q484.Rank
