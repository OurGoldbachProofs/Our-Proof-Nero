import SymSieveEndpoints
import SymSieveBoxDef
open Finset Filter
namespace SymPrime.Sieve

theorem box_endpoints {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (t : ℝ) (ht : 0 < t)
    {C D : ℝ} (hD : 0 ≤ D)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ a b : Fin r → ℕ, (∀ i, b i ≤ X) →
      (∑ h ∈ (Fintype.piFinset (fun i => Ico (a i) (b i))).filter
        (fun h => StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ)), boxWeight C h) ≤
      D * ∏ i, (((b i - a i : ℕ) : ℝ) + ε * X)) :
    ∀ᶠ N : ℕ in atTop,
      (∑ h ∈ (Fintype.piFinset (fun i => Ico (lo N (x i) t) (hi N (x i) t))).filter
        (fun h => StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ)), boxWeight C h) ≤
      D * 5^r * t^r * (Real.log N)^r := by
  obtain ⟨ε,hε,h⟩ := endpoints hr x t ht
  obtain ⟨T,hT⟩ := eventually_atTop.1 (upper ε hε)
  filter_upwards [h T] with N hN
  obtain ⟨X,lt,hX⟩ := hN
  refine (hT X lt (fun i => lo N (x i) t) (fun i => hi N (x i) t) (fun i => (hX i).1)).trans ?_
  calc
    _ ≤ D * ∏ _i : Fin r, 5*t*Real.log N := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hX i).2)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,mul_pow,mul_pow]; ring
#print axioms box_endpoints
end SymPrime.Sieve

