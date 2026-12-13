import SymAverageWeakReduce
import SymAverageWeakErgodic
import SymAverageWeakSpan
import SymAverageWeakIntegrate
import SymAverageWeakCorr
import SymAverageWeakWeights

open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

set_option maxHeartbeats 1400000
theorem weak_core
    (spec : ∀ (U : H ≃ₗᵢ[ℂ] H) (x y : H), (∀ v : H, ∀ c : ℂ, U v = c • v → inner ℂ x v = 0) →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖inner ℂ ((U ^ j) x) y‖) / n) atTop (𝓝 0))
    (vd : ∀ (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ), (∀ n, ‖a n‖ ≤ B) →
      (∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j))) →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖c j‖) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, a n) atTop (𝓝 0))
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (U : H ≃ₗᵢ[ℂ] H)
    (pos : ∀ n : ℕ, ∀ f : H, ∀ᵐ x ∂P, ((U^n) f) x = f (T n x))
    (neg : ∀ n : ℕ, ∀ f : H, ∀ᵐ x ∂P, ((U.symm^n) f) x = f (T (-↑n) x))
    (simple : ∀ c : ℂ, ∀ f g : H, U f = c • f → U g = c • g → f ≠ 0 → ∃ d : ℂ, g = d • f)
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (x : H) (hx : ∀ᵐ p ∂P, x p = (u p : ℂ))
    (orth : ∀ y : H, ∀ c : ℂ, U.symm y = c • y → inner ℂ x y = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) := by
  apply real_weight P T u v w t χ
  have bc {f : Ω → ℝ} (b : ∀ p, ‖f p‖ ≤ 1) : ∀ p, ‖(f p : ℂ)‖ ≤ 1 :=
    fun p => by simpa using b p
  have mc {f : Ω → ℝ} (h : Measurable f) : Measurable (fun p => (f p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp h
  let Uc := fun p => (u p : ℂ)
  let Vc := fun p => (v p : ℂ)
  let Wc := fun p => (w p : ℂ)
  refine continuous_weight (fun n : ℕ => ∫ p, Uc (T (-(n:ℤ)) p) * Vc p * Wc (T n p) ∂P) (weak_integrate_bound (μ := P) T Uc Vc Wc (bc bu) (bc bv) (bc bw)) ?_ t χ hc
  intro z hz
  obtain ⟨a,L,R,ba,br,corr,trace,ea⟩ :=
    weak_corr T hT grp idT U pos neg Uc Wc (mc hu) (mc hw) (bc bu) (bc bw) x hx z hz
  obtain ⟨e,f,_,_,_,_,sp⟩ := square_span U simple
  have small : ∀ g : H, Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, ‖inner ℂ (L j) g‖) / N) atTop (𝓝 0) := by
    intro g
    obtain ⟨y,eq⟩ := trace g
    refine (spec U.symm x y orth).congr' ?_
    filter_upwards with n
    simp only [eq]
  obtain ⟨c,av,zero⟩ := weak_reduce U a L R z hz br corr small e f sp (mean_square U)
  exact weak_integrate T Uc Vc Wc (mc hv) (bc bv) z a ea (vd a c 1 ba av zero)
#print axioms weak_core
end Sym.Average
