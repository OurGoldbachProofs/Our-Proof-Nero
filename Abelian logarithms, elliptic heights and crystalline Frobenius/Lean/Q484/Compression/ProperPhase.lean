import Q484.Compression.AssembleGrid
import Q484.Compression.SignedBound

noncomputable section
namespace Q484.Compression.CoordinateInputs
open Q484.Smooth Q484.Tensor Q484.Readout

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CoordinateInputs Ξ X D κ W k m J d₀ N full q)

/-- The linear phase r in CoordinateInputs.data, before restricting the indices. -/
def properPhase (ξ : Ξ) (l : Finset (Fin k)) (t : W × (Fin k → Fin N)) (i : σ) : ℂ :=
  let G := fun (_ : W) (a : Fin k → κ) (j : Fin k) =>
    if a j = u.p ξ j then (1 : ℤ) else 0
  let B := fun (w : W) (a : Fin k → κ) (j : Fin k) => u.offset ξ w j (a j)
  ∑ a, (signedFrequency G B l t.2 t.1 a : ℂ) *
    atomLinear full (gridLabelB full u.B₀) (u.Δ t.1 a) (u.proper t.1 a) i

theorem properPhase_bound (B : ℕ) (P : ℝ)
    (hoff : ∀ ξ w j a, (u.offset ξ w j a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (ξ : Ξ) (l : Finset (Fin k)) (t : W × (Fin k → Fin N))
    (i : σ) (hi : i ∈ fullᶜ) :
    ‖u.properPhase ξ l t i‖ ≤ (Fintype.card κ : ℝ)^k * (((N - 1 + B : ℕ) : ℝ)^k * P) := by
  let G := fun (_ : W) (a : Fin k → κ) (j : Fin k) =>
    if a j = u.p ξ j then (1 : ℤ) else 0
  let b := fun (w : W) (a : Fin k → κ) (j : Fin k) => u.offset ξ w j (a j)
  have hfreq (a : Fin k → κ) :
      ‖(signedFrequency G b l t.2 t.1 a : ℂ)‖ ≤ ((N - 1 + B : ℕ) : ℝ)^k := by
    have hu (j : Fin k) : (N - 1) * (G t.1 a j).natAbs + (b t.1 a j).natAbs ≤ N - 1 + B := by
      refine Nat.add_le_add ?_ (hoff ξ t.1 j (a j))
      by_cases h : a j = u.p ξ j <;> simp [G, h]
    have h := signedFrequency_bound G b l t.2 t.1 a (fun _ => N - 1 + B) hu
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [Complex.norm_intCast]
    have h' : |signedFrequency G b l t.2 t.1 a| ≤ (((N - 1 + B)^k : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact_mod_cast h'
  unfold properPhase
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin k → κ, (((N - 1 + B : ℕ) : ℝ)^k * P) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, atomLinear, dif_neg (Finset.mem_compl.mp hi)]
      exact mul_le_mul (hfreq a) (hp t.1 a i hi) (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

end Q484.Compression.CoordinateInputs
