import SymAverageWeakCore
import SymAverageWeakReverse
import SymAverageWeakSimple
import SymAverageWeakOrth
import SymAverageWeakKoop
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}

set_option maxHeartbeats 1600000
theorem weak_left
    (spec : ∀ (U : H ≃ₗᵢ[ℂ] H) (x y : H), (∀ v : H, ∀ c : ℂ, U v = c • v → inner ℂ x v = 0) →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖inner ℂ ((U ^ j) x) y‖) / n) atTop (𝓝 0))
    (vd : ∀ (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ), (∀ n, ‖a n‖ ≤ B) →
      (∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j))) →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖c j‖) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, a n) atTop (𝓝 0))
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
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) := by
  obtain ⟨U,pos,neg⟩ := koop T hT grp idT
  have hU : ∀ f : H, ∀ᵐ x ∂P, U f x = f (T 1 x) := fun f => by simpa using pos 1 f
  have simpU := square_simple erg U hU
  have mem : MemLp (fun p => (u p : ℂ)) 2 P :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hu).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa using bu p)
  have orth := weak_orth (μ := μ) (z := z) (S := S) U (mem.toLp _) (by
    filter_upwards [mem.coeFn_toLp] with p hp
    rw [hp,res]) hz hS (eigen U hU)
  exact weak_core spec vd T hT grp idT U pos neg simpU u v w hu hv hw bu bv bw
    (mem.toLp _) mem.coeFn_toLp orth.2 t χ hc
#print axioms weak_left

theorem weak_right
    (spec : ∀ (U : H ≃ₗᵢ[ℂ] H) (x y : H), (∀ v : H, ∀ c : ℂ, U v = c • v → inner ℂ x v = 0) →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖inner ℂ ((U ^ j) x) y‖) / n) atTop (𝓝 0))
    (vd : ∀ (a : ℕ → H) (c : ℕ → ℂ) (B : ℝ), (∀ n, ‖a n‖ ≤ B) →
      (∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j))) →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖c j‖) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, a n) atTop (𝓝 0))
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
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) := by
  obtain ⟨U,pos,neg⟩ := koop T hT grp idT
  have hU : ∀ f : H, ∀ᵐ x ∂P, U f x = f (T 1 x) := fun f => by simpa using pos 1 f
  have simpU := square_simple erg U hU
  have mem : MemLp (fun p => (w p : ℂ)) 2 P :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa using bw p)
  have orth := weak_orth (μ := μ) (z := z) (S := S) U (mem.toLp _) (by
    filter_upwards [mem.coeFn_toLp] with p hp
    rw [hp,res]) hz hS (eigen U hU)
  have r := weak_core spec vd (fun n => T (-n)) (fun n => hT (-n))
    (fun i j p => by rw [grp, neg_add_rev, add_comm]) (by simpa using idT)
    U.symm neg (by simpa using pos) (simple_symm U simpU)
    w v u hw hv hu bw bv bu (mem.toLp _) mem.coeFn_toLp orth.1 t χ hc
  simpa only [reverse_weight P T u v w] using r
#print axioms weak_right

end Sym.Average
