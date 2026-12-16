import Q473Plus.Exact.ProjectedFactor
import Q473Plus.Exact.SplitPresentation
import Q473Plus.Exact.TransposeOpen
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad Set Module
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [ProperSpace A] [IsUltrametricDist A]
    {N : Type} [Fintype N] [DecidableEq N] (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
local notation "Ambient" => N → ℚ_[p]

theorem tower_factor [CompactSpace H] (hr : 0 < (expSeries ℚ_[p] A).radius)
    (E : A →ₙ+* Module.End ℤ_[p] (Ambient)) (ct : Continuous fun z : A × (Ambient) => E z.1 z.2)
    (P : Module.End ℤ_[p] (Ambient)) (one : E 1 = P) (proj : ∀ x, P (P x) = P x)
    (a : H → A) (ca : Continuous a) (fixed : ∀ g ∈ ⋂ n, closedLevel H n, a g = 1)
    (lift : ∀ g x, E (a g) x = rationalTranspose H g (P x)) :
    ∀ᶠ n in atTop, ∃ u : ↥(closedLevel H n) → Module.End ℤ_[p] (Ambient),
      (∀ i, (Submodule.map P Lat).map (u i) = Submodule.map P Lat) ∧
      ∀ i x, x ∈ Submodule.map P Lat → E (matrixLog hr (a i.val)) x = rationalTranspose H i.val (u i x) - u i x := by
  have cp : Continuous P := by
    rw [← one]
    exact ct.comp (continuous_const.prodMk continuous_id)
  have ci : Continuous (integralInclusion (p := p) (ι := N)) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have compact : IsCompact (Submodule.map P Lat : Set (Ambient)) := (isCompact_range ci).image cp
  have op := open_of_span Lat integral_full
  obtain ⟨U,sub,ou,hu⟩ := mem_nhds_iff.mp (projected_factor hr E ct P one proj Lat compact op)
  obtain ⟨k,hk⟩ := exists_subset_nhds_of_compactSpace (V := closedLevel H) (U := a ⁻¹' U)
    (fun i j => ⟨max i j,closedLevel_anti H (le_max_left i j),closedLevel_anti H (le_max_right i j)⟩)
    (fun _ => isClosed_closure) ((ou.preimage ca).mem_nhdsSet.mpr
      (fun g hg => show a g ∈ U by rw [fixed g hg];exact hu))
  filter_upwards [eventually_ge_atTop k] with n hn
  choose u unit fac using fun i : ↥(closedLevel H n) => sub (hk (closedLevel_anti H hn i.property))
  refine ⟨u,unit,?_⟩
  intro i x hx
  have e := fac i x
  rw [lift] at e
  have pe : P (u i x) = u i x := by
    have m : u i x ∈ Submodule.map P Lat := by
      rw [← unit i]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,_,h⟩ := m
    rw [← h,proj]
  rwa [pe] at e
end Q473Plus.Exact
