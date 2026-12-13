import SymAverageSep
import SymAverageFactorSep
open MeasureTheory Filter Topology
namespace Sym.Average
set_option maxHeartbeats 3200000
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)
theorem detect [StandardBorelSpace Ω]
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
  have := lp_sep P
  exact detect_sep P T hT grp idT erg t χ hc hn hp
#print axioms detect
end Sym.Average
