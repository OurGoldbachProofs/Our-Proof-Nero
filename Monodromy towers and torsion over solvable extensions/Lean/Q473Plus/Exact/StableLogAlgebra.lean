import Q473Plus.Exact.CornerRepresentation
import Q473Plus.Exact.LogSpan
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A : Type*} [Group G] [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

theorem stable_log_algebra (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (D : ℕ → Subgroup G) (dec : Antitone D)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ D n, a g ∈ U) :
    ∃ S : Submodule ℚ_[p] A,
      (∀ᶠ n in atTop, Submodule.span ℚ_[p] ((matrixLog hr ∘ a) '' (D n : Set G)) = S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S := by
  let L := fun n => Submodule.span ℚ_[p] ((matrixLog hr ∘ a) '' (D n : Set G))
  have anti : Antitone L := fun _ _ h => Submodule.span_mono (Set.image_mono (dec h))
  obtain ⟨_,⟨k,rfl⟩,minimal⟩ :=
    exists_minimal_of_wellFoundedLT (fun T => T ∈ Set.range L) ⟨L 0,0,rfl⟩
  have eq : ∀ᶠ n in atTop, L n = L k := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact le_antisymm (anti hn) (minimal ⟨n,rfl⟩ (anti hn))
  refine ⟨L k,eq,?_⟩
  have near := ((matrixLog_tendsto hr).eventually
    (show ∀ᶠ x in 𝓝 (0 : A), x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius from
      Metric.eball_mem_nhds _ hr)).and (exp_matrixLog hr)
  obtain ⟨n,he,hn⟩ := (eq.and (shrink _ near)).exists
  rw [← he]
  unfold L
  rw [Set.image_eq_range]
  exact logSpanBracket (a.comp (D n).subtype) (fun g => matrixLog hr (a g.val))
    (fun g => (hn _ g.property).1) (fun g => (hn _ g.property).2)
end Q473Plus.Exact
