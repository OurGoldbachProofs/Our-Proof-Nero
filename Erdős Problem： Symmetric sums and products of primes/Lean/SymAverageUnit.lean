import SymAverageWeakDone
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}

set_option maxHeartbeats 1600000
theorem weak_left_unit
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (orthogonality : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, u x • b (z x) ∂P) = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) := by
  obtain ⟨U,pos,neg⟩ := koop T hT grp idT
  have hU : ∀ f : H, ∀ᵐ x ∂P, U f x = f (T 1 x) := fun f => by simpa using pos 1 f
  have simpU := square_simple erg U hU
  have mem : MemLp (fun p => (u p : ℂ)) 2 P :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hu).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa using bu p)
  have orth := weak_orth_of_integral (μ := μ) (z := z) U (mem.toLp _) mem.coeFn_toLp orthogonality (eigen U hU)
  exact weak_core spectral vdc T hT grp idT U pos neg simpU u v w hu hv hw bu bv bw
    (mem.toLp _) mem.coeFn_toLp orth.2 t χ hc
#print axioms weak_left_unit

theorem weak_right_unit
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1)
    (orthogonality : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, w x • b (z x) ∂P) = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) := by
  obtain ⟨U,pos,neg⟩ := koop T hT grp idT
  have hU : ∀ f : H, ∀ᵐ x ∂P, U f x = f (T 1 x) := fun f => by simpa using pos 1 f
  have simpU := square_simple erg U hU
  have mem : MemLp (fun p => (w p : ℂ)) 2 P :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa using bw p)
  have orth := weak_orth_of_integral (μ := μ) (z := z) U (mem.toLp _) mem.coeFn_toLp orthogonality (eigen U hU)
  have r := weak_core spectral vdc (fun n => T (-n)) (fun n => hT (-n))
    (fun i j p => by rw [grp, neg_add_rev, add_comm]) (by simpa using idT)
    U.symm neg (by simpa using pos) (simple_symm U simpU)
    w v u hw hv hu bw bv bu (mem.toLp _) mem.coeFn_toLp orth.1 t χ hc
  simpa only [reverse_weight P T u v w] using r
#print axioms weak_right_unit

end Sym.Average
