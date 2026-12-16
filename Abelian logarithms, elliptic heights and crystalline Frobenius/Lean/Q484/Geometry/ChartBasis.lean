import Q484.Geometry.AnalyticAxes
import Q484.Geometry.AnalyticBalls
import Q484.Geometry.BallSubgroup
import Q484.Geometry.InverseDerivative

namespace Q484.Geometry
open Filter Topology
variable {G V L : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [NormedAddCommGroup V] [IsUltrametricDist V]
  [NontriviallyNormedField L] [NormedSpace L V]

theorem open_subgroup_basis_of_analytic_coordinates (t : G → V) (s : V → G)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : G), s (t x) = x)
    (hts : ∀ᶠ x in 𝓝 (0 : V), t (s x) = x)
    (ha : AnalyticAt L (fun z : V × V => t (s z.1 + s z.2)) 0)
    (hi : AnalyticAt L (fun x : V => t (-s x)) 0) :
    ∀ W ∈ 𝓝 (0 : G), ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ W := by
  let F : V × V → V := fun z => t (s z.1 + s z.2)
  let I : V → V := fun x => t (-s x)
  have hs' : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
  have hm : ∀ᶠ z : G × G in 𝓝 0, F (t z.1,t z.2) = t (z.1 + z.2) := by
    have h1 : Tendsto Prod.fst (𝓝 (0 : G × G)) (𝓝 0) := continuous_fst.tendsto _
    have h2 : Tendsto Prod.snd (𝓝 (0 : G × G)) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [h1.eventually hst, h2.eventually hst] with z h1' h2'
    exact congrArg t (congrArg₂ (· + ·) h1' h2')
  have hd := chart_addition_derivative t s F ht0 hs' hts hm ha
  have hf0 : F 0 = 0 := by simp [F,hs0,ht0]
  have hi0 : I 0 = 0 := by simp [I,hs0,ht0]
  have hneg : ∀ᶠ z in 𝓝 (0 : V), s (I z) = -s z := by
    have h : Tendsto (fun z => -s z) (𝓝 0) (𝓝 0) := by simpa using hs'.neg
    exact h.eventually hst
  have hid : ∀ x, fderiv L I 0 x = -x := by
    apply inverse_derivative ha hd hi hi0
    filter_upwards [hneg] with x hx
    change t (s x + s (I x)) = 0
    rw [hx, add_neg_cancel, ht0]
  have hadd : ∀ᶠ z in 𝓝 (0 : V × V), s (F z) = s z.1 + s z.2 := by
    have h1 : Tendsto Prod.fst (𝓝 (0 : V × V)) (𝓝 0) := continuous_fst.tendsto _
    have h2 : Tendsto Prod.snd (𝓝 (0 : V × V)) (𝓝 0) := continuous_snd.tendsto _
    have h : Tendsto (fun z : V × V => s z.1 + s z.2) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, zero_add] using (hs'.comp h1).add (hs'.comp h2)
    exact h.eventually hst
  exact openSubgroup_of_chart t s F I ht ht0 hs hs0 hst hadd hneg
    (analytic_balls ha hf0 hd hi hi0 hid)

end Q484.Geometry
