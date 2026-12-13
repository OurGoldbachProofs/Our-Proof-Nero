import GapsSieveVarWeight
import GapsSieveVarBase
import GapsSieveVarRatio
import GapsSieveVarLimit
open Finset Filter Topology
namespace Gaps.Sieve
noncomputable section
def varB (W N : ℕ) : ℝ := (W.totient : ℝ)/W * Real.log N
def varD (W N K : ℕ) : ℝ := weightedMass W N (1/20) (fun t => varG K t ^ 2)

structure VarEstimates (K N W : ℕ) : Prop where
  posA : 0 < varA K
  posB : 0 < varB W N
  posD : 0 < varD W N K
  lower : 0.999 * varB W N ≤ varA K * varD W N K
  upper : varA K * varD W N K ≤ 1.001 * varB W N
  pair : ∀ m : ℕ, Real.log K ≤ 193*m →
    weightedMass W N (1/20) (varG K)^2 ≤ 2.95*(m:ℝ)/K * varB W N * varD W N K
  single : ∀ m : ℕ, 191*m ≤ Real.log K →
    2.84*(m:ℝ)/K * varB W N * varD W N K ≤ weightedMass W N (1/1000) (varG K)^2
  mean : (K:ℝ)*weightedMass W N (1/20) (fun t => varG K t^2*t) ≤ 1/60*varD W N K
  second : (K:ℝ)*weightedMass W N (1/20) (fun t => varG K t^2*t^2) ≤ 1/2000000*varD W N K

theorem varB_pos : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → 0 < varB W N := by
  filter_upwards [eventually_gt_atTop 1] with N hN
  intro W hW
  have h := Nat.totient_pos.mpr hW
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  unfold varB
  positivity

def WeightedTransfer : Prop :=
  ∀ {s C ε : ℝ}, 0 ≤ s → 0 < ε → ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 s) →
  ∀ᶠ N : ℕ in Filter.atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
  |((W:ℝ)/W.totient) / Real.log N * weightedMass W N s f - ∫ t in (0:ℝ)..s, f t| ≤ ε

theorem normalized_limit (ht : WeightedTransfer)
    {s : ℝ} (hs : 0 ≤ s) {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {l ε : ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 s))
    (h : Tendsto (fun k => a k * ∫ t in (0:ℝ)..s, f k t) atTop (𝓝 l)) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
    (l - ε)*varB W N ≤ a k * weightedMass W N s (f k) ∧
      a k * weightedMass W N s (f k) ≤ (l + ε)*varB W N := by
  refine var_limit h ?_ varB_pos he
  intro k C δ hδ
  filter_upwards [ht (C := C) hs hδ (hf k)] with N hN
  intro W hw hw'
  rw [show (varB W N)⁻¹ = ((W:ℝ)/W.totient) / Real.log N by
    simp only [varB, div_eq_mul_inv, mul_inv, inv_inv]; ring]
  exact hN W hw hw'

#print axioms normalized_limit
end
end Gaps.Sieve
