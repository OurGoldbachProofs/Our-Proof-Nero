import SymAverageWindow
import SymAverageCorrelation
import SymAverageReduced
import SymAverageFactor
open MeasureTheory Filter Topology
namespace Sym.Average
set_option maxHeartbeats 3200000
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)
theorem detect_sep [TopologicalSpace.SeparableSpace (Lp ℂ 2 P)]
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (t : Torus) (χ : Torus → ℝ)
    (hc : Continuous χ) (hn : ∀ x, 0 ≤ χ x) (hp : 0 < χ 0) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : T2Space K) (_ : CompactSpace K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K)
      (_ : IsProbabilityMeasure μ) (_ : μ.IsAddHaarMeasure) (a : K) (z : Ω → K)
      (f : K →+ (ℕ → AddCircle (1:ℝ))), Continuous f ∧ Function.Injective f ∧
      MeasurePreserving z P μ ∧ DenseRange (fun n : ℤ => n • a) ∧
      (∀ n : ℤ, ∀ᵐ x ∂P, z (T n x) = z x + n • a) ∧ Midpoint.Detect P T t χ μ (proj P z) := by
  obtain ⟨ι,hi,K,compact,a,z,hd,mz,rot,haar,⟨e,ce,inj⟩,eigen⟩ := kronecker T hT grp idT erg
  have sc : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hz : MeasurePreserving z P (P.map z) := ⟨mz,rfl⟩
  have prob : IsProbabilityMeasure (P.map z) := ⟨by rw [Measure.map_apply mz MeasurableSet.univ]; simp⟩
  obtain ⟨W,hW,hw⟩ := zero_window a t hd χ hc hn hp
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,compact,sc,
    inferInstance,inferInstance,P.map z,prob,haar,a,z,e,ce,inj,hz,hd,rot,W,hW,?_⟩
  intro A B C hA hB hC h y hy
  have lim := reduced_zero T hT grp idT erg hz eigen a rot t χ hc hA hB hC h
  have b : ∀ S x, ‖proj P z S x‖ ≤ 1 := fun S x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (proj_nonneg _ _ _ _)]
    exact proj_le_one _ _ _ _
  have pos := fun (r x : K) => mul_nonneg
    (mul_nonneg (proj_nonneg P z A (x-r)) (proj_nonneg P z B x)) (proj_nonneg P z C (x+r))
  have cont := correlation_continuous (P.map z) (proj_measurable P z A)
    (proj_measurable P z B) (proj_measurable P z C) (b A) (b B) (b C)
  have he := hw _ cont (fun r => integral_nonneg (pos r)) lim y hy
  have integ : Integrable (fun x => proj P z A (x-y) * proj P z B x * proj P z C (x+y)) (P.map z) := by
    refine (integrable_const (μ:=P.map z) (1:ℝ)).mono' ?_ (ae_of_all _ ?_)
    · exact ((((proj_measurable P z A).comp (measurable_id.sub measurable_const)).mul
        (proj_measurable P z B)).mul ((proj_measurable P z C).comp
        (measurable_id.add measurable_const))).aestronglyMeasurable
    · intro x
      simp only [norm_mul]
      exact mul_le_one₀ (mul_le_one₀ (b A _) (norm_nonneg _) (b B _)) (norm_nonneg _) (b C _)
  exact (integral_eq_zero_iff_of_nonneg (pos y) integ).mp he
#print axioms detect_sep
end Sym.Average
