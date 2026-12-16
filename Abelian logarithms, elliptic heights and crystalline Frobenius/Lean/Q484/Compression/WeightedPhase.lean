import Q484.Compression.AssembleWeighted

noncomputable section
namespace Q484.Compression.WeightedInputs
open Q484.Smooth Q484.Tensor Q484.Readout

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : WeightedInputs Ξ X D κ W k m J d₀ N full q)

/-- The linear phase in the weighted assembly, before restriction. -/
def properPhase (ξ : Ξ) (l : Finset (Fin k)) (t : W × (Fin k → Fin N)) (i : σ) : ℂ :=
  ∑ a, (u.x ξ l t.2 t.1 a : ℂ) *
    atomLinear full (gridLabelB full u.B₀) (u.Δ t.1 a) (u.proper t.1 a) i

theorem properPhase_bound (B : ℕ) (P : ℝ)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B ^ k)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (ξ : Ξ) (l : Finset (Fin k)) (t : W × (Fin k → Fin N))
    (i : σ) (hi : i ∈ fullᶜ) :
    ‖u.properPhase ξ l t i‖ ≤ (Fintype.card κ : ℝ)^k * ((B : ℝ)^k * P) := by
  have hfreq (a : Fin k → κ) : ‖(u.x ξ l t.2 t.1 a : ℂ)‖ ≤ (B : ℝ)^k := by
    rw [Complex.norm_intCast]
    have h : |u.x ξ l t.2 t.1 a| ≤ ((B^k : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hoff ξ l t.2 t.1 a
    exact_mod_cast h
  unfold properPhase
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin k → κ, ((B : ℝ)^k * P) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, atomLinear, dif_neg (Finset.mem_compl.mp hi)]
      exact mul_le_mul (hfreq a) (hp t.1 a i hi) (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

end Q484.Compression.WeightedInputs
