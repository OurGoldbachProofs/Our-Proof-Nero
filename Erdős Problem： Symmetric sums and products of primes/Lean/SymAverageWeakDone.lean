import SymAverageWeak
import SymAverageSpectral
import SymAverageVdc
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}

set_option maxHeartbeats 1600000
theorem weak_left_done
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (S : Set Ω) (hS : MeasurableSet S)
    (res : ∀ p, u p = S.indicator (fun _ => (1 : ℝ)) p - proj P z S (z p))
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) :=
  weak_left spectral vdc T hT grp idT erg hz eigen u v w hu hv hw bu bv bw S hS res t χ hc
#print axioms weak_left_done
theorem weak_right_done
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (S : Set Ω) (hS : MeasurableSet S)
    (res : ∀ p, w p = S.indicator (fun _ => (1 : ℝ)) p - proj P z S (z p))
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) :=
  weak_right spectral vdc T hT grp idT erg hz eigen u v w hu hv hw bu bv bw S hS res t χ hc
#print axioms weak_right_done
end Sym.Average
