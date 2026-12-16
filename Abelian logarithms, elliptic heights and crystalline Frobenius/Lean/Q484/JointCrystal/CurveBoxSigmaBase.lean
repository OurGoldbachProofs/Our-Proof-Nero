import Q484.JointCrystal.CurveBoxSigmaSum

namespace Q484.JointCrystal
open Q484.Signed Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]

theorem curveBoxSigmaBase (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart W v) {r : ℝ} (hr : 0 < r) :
    ∃ U : AddSubgroup K, (U : Set K) ∈ 𝓝 (0 : K) ∧ Infinite U ∧
      (∀ z ∈ U, ‖z‖ < r) ∧ ∃ l : U →+ W.Point, Function.Injective l ∧
        ∀ z : U, l z = d.germPoint z := by
  obtain ⟨a,ha,add⟩ := curveBoxSigmaDisk p W h₁ h₃ d
  obtain ⟨s,hs,inj⟩ := d.local_injective p d.germPoint d.germPoint_zero
    (d.germPoint_eventually p h₁ h₃)
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (inter_mem (Metric.ball_mem_nhds (0 : K) ha) (Metric.ball_mem_nhds (0 : K) hr)))
  let U : AddSubgroup K := {
    carrier := Metric.ball 0 b
    zero_mem' := Metric.mem_ball_self hb
    add_mem' := by
      intro x y hx hy
      simp only [Metric.mem_ball,dist_zero_right] at hx hy ⊢
      exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
    neg_mem' := by
      intro x hx
      simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hx }
  have nh : (U : Set K) ∈ 𝓝 (0 : K) := Metric.ball_mem_nhds _ hb
  have inf : Infinite U := by
    constructor
    intro fin
    exact (infinite_of_mem_nhds _ nh) (Set.toFinite (U : Set K))
  have small (z : U) : ‖(z : K)‖ < a := by
    simpa only [Metric.mem_ball,dist_zero_right] using (sub z.property).2.1
  let l : U →+ W.Point := {
    toFun := fun z => d.germPoint z
    map_zero' := d.germPoint_zero
    map_add' := fun x y => add _ _ (small x) (small y) }
  refine ⟨U,nh,inf,?_,l,?_,fun _ => rfl⟩
  · intro z hz
    simpa only [Metric.mem_ball,dist_zero_right] using (sub hz).2.2
  · intro x y e
    exact Subtype.ext (inj (sub x.property).1 (sub y.property).1 e)

end Q484.JointCrystal
