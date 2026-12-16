import Q473Plus.Cad.ParameterInverse

open Filter Topology NormedSpace Set

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem parameter_box (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) :
    ∃ (n : ℕ) (φ : (Fin n → ℚ_[p]) → G) (Q : Set (Fin n → ℚ_[p])),
      IsCompact Q ∧ IsOpen Q ∧ Q.Nonempty ∧ Continuous φ ∧
      (∀ W ⊆ Q, IsOpen W → IsOpen (φ '' W)) ∧
      ∀ z ∈ Q, AnalyticAt ℚ_[p] (fun x => (ρ (φ x) : A)) z := by
  classical
  let M := curveSpace ℚ_[p] ρ ⊤
  obtain ⟨q, hq⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  let e := (Module.finBasis ℚ_[p] M).equivFun
  let D := (M.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  let P := (e.toLinearMap.comp q).toContinuousLinearMap
  have hl : ∀ x, P (D x) = x := by
    intro x
    exact (congrArg e (LinearMap.congr_fun hq (e.symm x))).trans (e.apply_symm_apply x)
  have hr' : ∀ x ∈ M, D (P x) = x := by
    intro x hx
    have h : q x = (⟨x,hx⟩ : M) := LinearMap.congr_fun hq ⟨x,hx⟩
    exact congrArg Subtype.val ((e.symm_apply_apply (q x)).trans h)
  obtain ⟨φ,V,hV,ho,ha⟩ := parameter_inverse hr ρ he D P
    (fun x => (e.symm x).property) hl hr'
  obtain ⟨r,hr0,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let Q := Metric.closedBall (0 : Fin (Module.finrank ℚ_[p] M) → ℚ_[p]) r
  have hu : IsOpen Q := IsUltrametricDist.isOpen_closedBall _ hr0.ne'
  have hc : IsCompact Q := isCompact_closedBall _ _
  let ψ := fun t => if t ∈ Q then φ t else 1
  have hh (t) (ht : t ∈ Q) : ψ =ᶠ[𝓝 t] φ := by
    filter_upwards [hu.mem_nhds ht] with x hx
    exact if_pos hx
  refine ⟨_, ψ, Q, hc, hu, ⟨0, Metric.mem_closedBall_self hr0.le⟩,
    continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Q
    · have ht' : ContinuousAt φ t := he.continuousAt_iff.mpr (ha t (hrV ht)).continuousAt
      exact ht'.congr (hh t ht).symm
    · apply (continuousAt_const (y := (1 : G))).congr
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds ht] with x hx
      exact (if_neg hx).symm
  · intro W hw hw'
    rw [Set.EqOn.image_eq (show EqOn ψ φ W from fun t ht => (hh t (hw ht)).self_of_nhds)]
    exact ho W (hw.trans hrV) hw'
  · intro z hz
    apply (ha z (hrV hz)).congr
    filter_upwards [hh z hz] with t ht
    rw [ht]

end Q473Plus.Cad
