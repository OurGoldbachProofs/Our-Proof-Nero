import Q473Plus.Cad.ZeroLocus

open MeasureTheory Set Filter Topology

namespace Q473Plus.Cad

theorem common_expansion {k : Type*} [NontriviallyNormedField k] [CompleteSpace k]
    {f : k → k} {c : k} {p : FormalMultilinearSeries k k k} {r δ : ENNReal}
    (hf : HasFPowerSeriesOnBall f p c r) (hr : δ + δ + δ < r) :
    ∀ x ∈ Metric.eball c δ, ∃ (q : FormalMultilinearSeries k k k) (s : ENNReal),
      HasFPowerSeriesOnBall f q x s ∧ Metric.eball c δ ⊆ Metric.eball x s := by
  intro x hx
  have hxc : edist x c < δ := hx
  have hn : (‖x - c‖₊ : ENNReal) < δ := by simpa [eDist_eq_eNorm_sub] using! hxc
  have hδ : δ ≤ δ + δ + δ := le_add_left le_rfl
  have he := hf.changeOrigin (hn.trans_le (hδ.trans hr.le))
  rw [add_sub_cancel] at he
  refine ⟨_, _, he, fun y hy => ?_⟩
  change edist y x < r - (‖x - c‖₊ : ENNReal)
  have hdist : edist y x ≤ δ + δ :=
    (edist_triangle y c x).trans (add_le_add
      (show edist y c < δ from hy).le (by rw [edist_comm]; exact hxc.le))
  exact lt_of_not_ge fun h =>
    (not_le_of_gt hr) ((tsub_le_iff_right.mp h).trans (add_le_add hdist hn.le))

/-- One-variable analytic zero sets on a disc of common convergence.
No connectedness assumption on the ground field is used. -/
theorem disc_zero_null {k : Type*} [NontriviallyNormedField k]
    [SecondCountableTopology k] [MeasurableSpace k]
    (μ : Measure k) [NullSingletonClass μ] (B : Set k) (f : k → k)
    (hp : ∀ x ∈ B, ∃ (p : FormalMultilinearSeries k k k) (r : ENNReal),
      HasFPowerSeriesOnBall f p x r ∧ B ⊆ Metric.eball x r)
    (y : k) (hy : y ∈ B) (hne : f y ≠ 0) :
    μ (B ∩ {x | f x = 0}) = 0 := by
  let Z := B ∩ {x | f x = 0}
  have hd : IsDiscrete Z := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro x hx
    obtain ⟨p, r, hf, hs⟩ := hp x hx.1
    have hn : p ≠ 0 := by
      intro he
      subst p
      exact hne ((hf.hasSum_sub (hs hy)).unique hasSum_zero)
    apply Disjoint.eq_bot
    rw [Filter.disjoint_principal_right]
    exact (hf.hasFPowerSeriesAt.locally_ne_zero hn).mono fun z hz h => hz h.2
  have hl : IsLindelof Z := isLindelof_iff_lindelofSpace.mpr inferInstance
  exact (hl.countable_of_isDiscrete hd).measure_zero μ

/-- Induction step for a polydisc. Fix a single nonzero value and
slice in both directions through it to avoid coefficient extraction. -/
theorem product_zero_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (Z : Set (X × Y)) (hm : MeasurableSet Z)
    (u : X) (v : Y) (hne : (u, v) ∉ Z)
    (hx : ∀ y, (∀ x, (x, y) ∈ Z) ∨ μ {x | (x, y) ∈ Z} = 0)
    (hy : ∀ x, (∀ y, (x, y) ∈ Z) ∨ ν {y | (x, y) ∈ Z} = 0) :
    (μ.prod ν) Z = 0 := by
  apply slice_null μ ν Z hm {x | (x, v) ∈ Z}
  · exact (hx v).resolve_left (fun h => hne (h u))
  · exact fun x h => (hy x).resolve_left (fun ha => h (ha v))

end Q473Plus.Cad
