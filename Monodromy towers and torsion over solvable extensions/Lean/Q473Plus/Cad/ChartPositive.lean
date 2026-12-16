import Q473Plus.Cad.LocalEquations
import Q473Plus.Cad.HaarTransfer

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Q473Plus.Cad

variable {k G A : Type*} [NontriviallyNormedField k] [MeasurableSpace k] [BorelSpace k]
  [CompleteSpace k] [SecondCountableTopology k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup A] [NormedSpace k A] [FiniteDimensional k A]

theorem positive_analytic_interior (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (ν : Measure k) [NullSingletonClass ν] [SigmaFinite ν]
    {n : ℕ} [Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    (Q : Set (Fin n → k)) (hq : IsCompact Q) (hqo : IsOpen Q)
    (hp : Measure.pi (fun _ : Fin n => ν) Q ≠ 0)
    (φ : (Fin n → k) → G) (hm : Measurable φ) (hc : ContinuousOn φ Q)
    (ho : ∀ W ⊆ Q, IsOpen W → IsOpen (φ '' W))
    (Z : Set G) (hz : IsClosed Z) (hpos : μ Z ≠ 0)
    (heq : ∀ g z, z ∈ Q → φ z * g ∈ Z →
      ∃ F : (Fin n → k) → A, AnalyticAt k F z ∧
        ∀ᶠ x in 𝓝 z, φ x * g ∈ Z ↔ F x = 0) : (interior Z).Nonempty := by
  classical
  let E := fun g => Q ∩ {x | φ x * g ∈ Z}
  choose F ha he using (fun (g : G) (z : E g) => heq g z.val z.property.1 z.property.2)
  have he' (g : G) (z : E g) : ∀ᶠ x in 𝓝 z.val, x ∈ E g ↔ F g z x = 0 := by
    filter_upwards [hqo.mem_nhds z.property.1, he g z] with x hx hh
    exact ⟨fun h => hh.mp h.2, fun h => ⟨hx, hh.mpr h⟩⟩
  choose δ hd hs hv hf using
    (fun (g : G) (z : E g) => local_equations (E g) z.val (F g z) (ha g z) (he' g z))
  let B := fun (g : G) (z : E g) => Metric.eball (0 : k) (δ g z)
  let U := fun (g : G) (z : E g) => (fun t => z.val + t) '' polyBox (B g z) n
  refine haar_chart_interior μ ν Q hq hp φ hm hc ho Z hz hpos (ι := fun g => ↥(E g))
    U ?_ ?_ (fun _ z => z.val) B (fun _ _ => Set.surjOn_image _ _)
    (J := fun _ _ => A →L[k] k) (fun g z l t => l (F g z (z.val+t))) hs hv hf
  · intro g z
    unfold U B
    rw [box_eball n _ (hd g z)]
    exact (Homeomorph.addLeft z.val).isOpenMap _ Metric.isOpen_eball
  · intro g x hx
    let z : E g := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨z, 0, ?_, add_zero x⟩
    unfold B
    rw [box_eball n _ (hd g z)]
    exact Metric.mem_eball_self (by exact_mod_cast hd g z)

end Q473Plus.Cad
