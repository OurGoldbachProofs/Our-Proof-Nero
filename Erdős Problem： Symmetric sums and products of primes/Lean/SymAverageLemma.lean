import SymCesaro
import SymAverage
import SymAverageOrbit
import SymAverageDifference
open MeasureTheory Filter Topology
namespace Sym.Average
set_option maxHeartbeats 4200000
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)
theorem average_lemma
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
          Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n • t) *
            ∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂P) atTop
            (𝓝 (∫ p : J, χ p.val.2 * ∫ y, U (y - p.val.1) * V y * W (y + p.val.1) ∂μ ∂ν)) := by
  obtain ⟨K,grpK,topK,ctK,twoK,compactK,secondK,msK,borK,μ,pμ,hμ,a,z,hz,hd,rot,
    J,cJ,mJ,bJ,ν,pν,hν,eq,avg⟩ := triple_average P T hT grp idT erg t
  refine ⟨K,grpK,topK,ctK,twoK,compactK,secondK,msK,borK,μ,pμ,hμ,a,z,hz,hd,rot,
    J,cJ,mJ,bJ,ν,pν,hν,eq,?_⟩
  intro u v w hu hv hw M pos bu bv bw
  obtain ⟨U,V,W,mU,mV,mW,uU,vV,wW,limit⟩ := avg u v w hu hv hw M pos bu bv bw
  exact ⟨U,V,W,mU,mV,mW,uU,vV,wW,fun χ hχ => one_based (limit χ hχ)⟩
#print axioms average_lemma
end Sym.Average
