import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

namespace Q484.Tubes

open Filter Metric Set Topology

/-- A single compact family of discs with uniform inner and outer boundary bounds. -/
theorem exists_collar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x : X} {c : ℂ} {f : X × ℂ → ℂ} {T : Set (X × ℂ)}
    (hT : T ∈ 𝓝 (x,c))
    (hf : ∀ᶠ p in 𝓝 (x,c), ContinuousAt f p ∧ AnalyticAt ℂ (fun z ↦ f (p.1,z)) p.2)
    (hne : ¬ (fun z ↦ f (x,z)) =ᶠ[𝓝 c] 0) :
    ∃ (K : Set X) (r δ M : ℝ), IsCompact K ∧ x ∈ interior K ∧
      0 < r ∧ 0 < δ ∧ 0 < M ∧ K ×ˢ closedBall c (4*r) ⊆ T ∧
      ∀ y ∈ K, AnalyticOnNhd ℂ (fun z ↦ f (y,z)) (closedBall c (4*r)) ∧
        (∀ z ∈ sphere c (4*r), ‖f (y,z)‖ ≤ M) ∧ (∀ z ∈ sphere c r, δ ≤ ‖f (y,z)‖) := by
  have h0 := hf.self_of_nhds
  have hn : ∀ᶠ z in 𝓝[≠] c, f (x,z) ≠ 0 :=
    h0.2.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  obtain ⟨b,hb,hbn⟩ := Metric.mem_nhdsWithin_iff.mp hn
  have hM : ∀ᶠ p in 𝓝 (x,c), ‖f p‖ < ‖f (x,c)‖ + 1 :=
    h0.1.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hT (hf.and hM))
  let r := min a b / 8
  have hr : 0 < r := div_pos (lt_min ha hb) (by norm_num)
  have hra : 4*r < a := by unfold r; linarith [min_le_left a b]
  have hrb : r < b := by unfold r; linarith [min_le_right a b]
  have small (y : X) (hy : y ∈ ball x a) (z : ℂ) (hz : z ∈ closedBall c (4*r)) :
      (y,z) ∈ ball (x,c) a := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hy) ((mem_closedBall.mp hz).trans_lt hra)
  have inner : sphere c r ⊆ closedBall c (4*r) := by
    intro z hz
    rw [mem_closedBall, mem_sphere.mp hz]
    linarith
  have hsub : ({x} : Set X) ×ˢ sphere c r ⊆ interior {p | f p ≠ 0} := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = x at hy
    subst y
    have hd : dist z c = r := mem_sphere.mp hz
    have hzc : z ≠ c := dist_pos.mp (hr.trans_eq hd.symm)
    have hz0 : f (x,z) ≠ 0 := hbn ⟨mem_ball.mpr (hd.trans_lt hrb), hzc⟩
    have hc : ContinuousAt f (x,z) := (hs (small x (mem_ball_self ha) z (inner hz))).2.1.1
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually_ne hz0)
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere c r) isOpen_interior hsub
  obtain ⟨d,hd,hK⟩ := (Metric.nhds_basis_closedBall.mem_iff).mp
    (inter_mem (hU.mem_nhds (hx (mem_singleton x))) (ball_mem_nhds x ha))
  have hc : ContinuousOn (fun p ↦ ‖f p‖) (closedBall x d ×ˢ sphere c r) := by
    intro p hp
    have hcp : ContinuousAt f p :=
      (hs (small p.1 (hK hp.1).2 p.2 (inner hp.2))).2.1.1
    exact hcp.norm.continuousWithinAt
  have hp : ∀ p ∈ closedBall x d ×ˢ sphere c r, 0 < ‖f p‖ := by
    intro p hp
    have hu : p ∈ U ×ˢ V := ⟨(hK hp.1).1,hV hp.2⟩
    exact norm_pos_iff.mpr (interior_subset (hUV hu))
  obtain ⟨δ,hδ,hmin⟩ :=
    ((isCompact_closedBall x d).prod (isCompact_sphere c r)).exists_forall_le' hc hp
  refine ⟨closedBall x d,r,δ,‖f (x,c)‖ + 1,isCompact_closedBall x d,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hd),hr,hδ,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_,?_⟩
  · intro p hp
    exact (hs (small p.1 (hK hp.1).2 p.2 hp.2)).1
  intro y hy
  refine ⟨fun z hz ↦ (hs (small y (hK hy).2 z hz)).2.1.2,?_,
    fun z hz ↦ hmin (y,z) ⟨hy,hz⟩⟩
  intro z hz
  exact (hs (small y (hK hy).2 z (sphere_subset_closedBall hz))).2.2.le

end Q484.Tubes

