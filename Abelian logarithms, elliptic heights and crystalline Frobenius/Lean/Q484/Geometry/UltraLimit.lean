import Q484.Geometry.UltraValuation

namespace Q484.Geometry
open Filter Topology
noncomputable section

variable {I : Type} (u : Ultrafilter I) (K : Type) [NontriviallyNormedField K] [ProperSpace K]

private theorem bounded_rep (x : boundedRing u K) :
    ∃ f : I → K, (↑f : UltraField u K) = x.val := by
  have h : ∀ a : UltraField u K, ∃ f : I → K, (↑f : UltraField u K) = a :=
    fun a => Germ.inductionOn a fun f => ⟨f, rfl⟩
  exact h x.val

private theorem bounded_limit_exists (x : boundedRing u K) :
    ∃ a : K, ∀ f : I → K, (↑f : UltraField u K) = x.val →
      Tendsto f (u : Filter I) (𝓝 a) := by
  obtain ⟨f, hf⟩ := bounded_rep u K x
  obtain ⟨R, hR⟩ := (mem_boundedRing_iff u K f).mp (hf.symm ▸ x.property)
  have hm : Metric.closedBall (0 : K) R ∈ Ultrafilter.map f u := by
    change ∀ᶠ i in (u : Filter I), f i ∈ Metric.closedBall (0 : K) R
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : K) R).ultrafilter_le_nhds' _ hm
  refine ⟨a, fun g hg => ?_⟩
  exact (show Tendsto f (u : Filter I) (𝓝 a) from ha).congr'
    (Germ.coe_eq.mp (hf.trans hg.symm))

/-- Specialization of a bounded germ to its ultrafilter limit. -/
def limitHom : boundedRing u K →+* K where
  toFun x := (bounded_limit_exists u K x).choose
  map_zero' := tendsto_nhds_unique
    ((bounded_limit_exists u K 0).choose_spec (fun _ => 0) rfl) tendsto_const_nhds
  map_one' := tendsto_nhds_unique
    ((bounded_limit_exists u K 1).choose_spec (fun _ => 1) rfl) tendsto_const_nhds
  map_add' x y := by
    obtain ⟨f, hf⟩ := bounded_rep u K x
    obtain ⟨g, hg⟩ := bounded_rep u K y
    have h : (↑(fun i => f i + g i) : UltraField u K) = (x + y).val :=
      congrArg₂ (· + ·) hf hg
    exact tendsto_nhds_unique ((bounded_limit_exists u K (x + y)).choose_spec _ h)
      (((bounded_limit_exists u K x).choose_spec f hf).add
        ((bounded_limit_exists u K y).choose_spec g hg))
  map_mul' x y := by
    obtain ⟨f, hf⟩ := bounded_rep u K x
    obtain ⟨g, hg⟩ := bounded_rep u K y
    have h : (↑(fun i => f i * g i) : UltraField u K) = (x * y).val :=
      congrArg₂ (· * ·) hf hg
    exact tendsto_nhds_unique ((bounded_limit_exists u K (x * y)).choose_spec _ h)
      (((bounded_limit_exists u K x).choose_spec f hf).mul
        ((bounded_limit_exists u K y).choose_spec g hg))

theorem tendsto_limitHom (x : boundedRing u K) (f : I → K)
    (hf : (↑f : UltraField u K) = x.val) :
    Tendsto f (u : Filter I) (𝓝 (limitHom u K x)) :=
  (bounded_limit_exists u K x).choose_spec f hf

@[simp] theorem limitHom_constantHom (a : K) :
    limitHom u K (constantHom u K a) = a :=
  tendsto_nhds_unique (tendsto_limitHom u K _ (fun _ => a) rfl) tendsto_const_nhds

theorem limitHom_comp_constantHom :
    (limitHom u K).comp (constantHom u K) = RingHom.id K :=
  RingHom.ext (limitHom_constantHom u K)

theorem limitHom_surjective : Function.Surjective (limitHom u K) :=
  fun a => ⟨constantHom u K a, limitHom_constantHom u K a⟩

end
end Q484.Geometry
