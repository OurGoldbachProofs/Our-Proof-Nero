import Q473Plus.Surface.Comparison

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A]

theorem continuous_lattice_log (hr : 0 < (expSeries ℚ_[p] A).radius)
    (M : Submodule ℤ_[p] A) (fg : M.FG)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ M, matrixLog hr (exp x) = x)
    (U : Subgroup Aˣ) (mem : ∀ g ∈ U, ∃ x ∈ M, exp x = g.val) :
    ContinuousOn (fun g : Aˣ => matrixLog hr g.val) (U : Set Aˣ) := by
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (Submodule.isCompact_of_fg fg)
  let f := fun x : M => exp x.val
  have ct : ContinuousOn (exp : A → A) (Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) :=
    continuousOn_exp
  have cf : Continuous f := continuousOn_iff_continuous_restrict.mp
    (ct.mono (show (M : Set A) ⊆ _ from fun x hx => small x hx))
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext ((left _ x.property).symm.trans
      ((congrArg (matrixLog hr) eq).trans (left _ y.property)))
  have lift (g : U) : ∃ x : M, f x = g.val.val := by
    obtain ⟨x,hx,e⟩ := mem _ g.property
    exact ⟨⟨x,hx⟩,e⟩
  choose l hl using lift
  have cl : Continuous l := by
    apply (cf.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    rw [show f ∘ l = (fun g : U => g.val.val) from funext hl]
    exact Units.continuous_val.comp continuous_subtype_val
  apply continuousOn_iff_continuous_restrict.mpr
  have eq : (fun g : U => matrixLog hr g.val.val) = (fun g => (l g).val) := by
    funext g
    rw [← hl g]
    exact left _ (l g).property
  change Continuous (fun g : U => matrixLog hr g.val.val)
  rw [eq]
  exact continuous_subtype_val.comp cl

end Q473Plus.Surface

