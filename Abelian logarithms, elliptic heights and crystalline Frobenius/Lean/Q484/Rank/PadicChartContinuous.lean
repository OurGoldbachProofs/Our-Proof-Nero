import Q484.Rank.PadicGerm
import Q484.Rank.PadicValues

namespace Q484.Rank
open Q484.Geometry AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] AbelianVariety.ambientTopology

theorem padicValues_continuousAt_zero (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) :
    ContinuousAt (padicValues A p D) 0 := by
  apply tendsto_pi_nhds.mpr
  intro i V hV
  obtain ⟨W, hWV, ho, hw⟩ := mem_nhds_iff.mp hV
  have h₀ := (padicSection_mem A p D.U D.he).self_of_nhds
  have hopen : IsOpen {x : A.pointsOver ℚ_[p] |
      ∃ hx : x.toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∈ D.U,
        sectionValue D.U (D.coord i) x.toMul.left hx ∈ W} :=
    fieldPoint_isOpen (A := A.variety) (L := ℚ_[p]) D.U (D.coord i) W ho
  have hz : D.eval (0 : A.pointsOver ℚ_[p]).toMul h₀ i ∈ W := by
    change padicValues A p D 0 i ∈ W at hw
    rw [padicValues, dite_eq_left h₀] at hw
    exact hw
  apply mem_of_superset (hopen.mem_nhds (show (0 : A.pointsOver ℚ_[p]) ∈ _ from ⟨h₀, hz⟩))
  rintro x ⟨hx, hval⟩
  change padicValues A p D x i ∈ V
  rw [padicValues, dite_eq_left hx]
  exact hWV hval

theorem continuousAt_of_local_add {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    (exp : E → G) (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    {U : Set E} (hU : U ∈ 𝓝 0)
    (ha : ∀ x ∈ U, ∀ y ∈ U, exp (x + y) = exp x + exp y)
    (x : E) (hx : x ∈ U) : ContinuousAt exp x := by
  have hs : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, id_eq] using (show Tendsto (fun y : E => y) (𝓝 x) (𝓝 x) from tendsto_id).sub
      (tendsto_const_nhds (x := x))
  have ht : Tendsto exp (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, h0] using he
  have hc : Tendsto (fun y => exp x + exp (y - x)) (𝓝 x) (𝓝 (exp x)) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := exp x)).add (ht.comp hs)
  apply hc.congr'
  filter_upwards [hs.eventually hU] with y hy
  rw [← ha x hx (y - x) hy, add_comm x, sub_add_cancel]

end Q484.Rank

