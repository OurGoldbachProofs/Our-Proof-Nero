import SymAverageProject
import SymAverage
import SymAverageOrbit
import SymAverageDifference
open MeasureTheory Filter Topology
namespace Sym.Average
set_option maxHeartbeats 4200000
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)
theorem triple_average
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (t : Torus) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : T2Space K) (_ : CompactSpace K) (_ : SecondCountableTopology K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K)
      (_ : IsProbabilityMeasure μ) (_ : μ.IsAddHaarMeasure) (a : K) (z : Ω → K),
      MeasurePreserving z P μ ∧ DenseRange (fun n : ℤ => n • a) ∧
      (∀ n : ℤ, ∀ᵐ x ∂P, z (T n x) = z x + n • a) ∧
      ∃ (J : AddSubgroup (K × (Torus))) (_ : CompactSpace J)
        (_ : MeasurableSpace J) (_ : BorelSpace J) (ν : Measure J)
        (_ : IsProbabilityMeasure ν) (_ : ν.IsAddHaarMeasure),
        (J : Set (K × (Torus))) = closure (Set.range fun n : ℤ => n • (a,t)) ∧
        ∀ (u v w : Ω → ℝ), Measurable u → Measurable v → Measurable w →
        ∀ M : ℝ, 0 < M → (∀ x, |u x| ≤ M) → (∀ x, |v x| ≤ M) → (∀ x, |w x| ≤ M) →
        ∃ (U V W : K → ℝ), Measurable U ∧ Measurable V ∧ Measurable W ∧
          (∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, (u x - U (z x)) • b (z x) ∂P) = 0) ∧
          (∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, (v x - V (z x)) • b (z x) ∂P) = 0) ∧
          (∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, (w x - W (z x)) • b (z x) ∂P) = 0) ∧
          ∀ χ : Torus → ℝ, Continuous χ →
          Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
            ∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂P) atTop
            (𝓝 (∫ p : J, χ p.val.2 * ∫ y, U (y - p.val.1) * V y * W (y + p.val.1) ∂μ ∂ν)) := by
  have := lp_sep P
  obtain ⟨ι,hi,K,compact,a,z,hd,mz,rot,haar,_,eigen⟩ := kronecker T hT grp idT erg
  have sc : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hz : MeasurePreserving z P (P.map z) := ⟨mz,rfl⟩
  have prob : IsProbabilityMeasure (P.map z) := ⟨by rw [Measure.map_apply mz MeasurableSet.univ]; simp⟩
  obtain ⟨J,cJ,mJ,bJ,ν,pν,hν,eq,avg⟩ := orbit_average a t hd (P.map z)
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,compact,sc,
    inferInstance,inferInstance,P.map z,prob,haar,a,z,hz,hd,rot,J,cJ,mJ,bJ,ν,pν,hν,eq,?_⟩
  intro u v w hu hv hw M pos bu bv bw
  have hu' := project_measurable P z u M
  have hv' := project_measurable P z v M
  have hw' := project_measurable P z w M
  have ou := project_orthogonal P hz hu bu
  have ov := project_orthogonal P hz hv bv
  have ow := project_orthogonal P hz hw bw
  refine ⟨_,_,_,hu',hv',hw',ou,ov,ow,?_⟩
  intro χ hc
  have d := projected_difference T hT grp idT erg hz eigen u v w _ _ hu hv hw hu' hw' M pos bu bv bw
    (project_bound P z u pos.le) (project_bound P z w pos.le) ou ow t χ hc
  have h := avg χ hc _ _ _ hu' hv' hw' M (by simpa only [Real.norm_eq_abs] using project_bound P z u pos.le)
    (by simpa only [Real.norm_eq_abs] using project_bound P z v pos.le)
    (by simpa only [Real.norm_eq_abs] using project_bound P z w pos.le)
  have eqn := fun n : ℕ => project_transfer P hz u hu bu v hv bv w hw bw T a n (rot _) (rot _)
  simp_rw [eqn] at d
  simpa only [sub_add_cancel,zero_add] using d.add h
#print axioms triple_average
end Sym.Average
