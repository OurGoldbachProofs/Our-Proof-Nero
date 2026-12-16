import Q473Plus.Exact.StableImage
import Q473Plus.Exact.PhaseColumns

namespace Q473Plus.Exact
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {N S I J : Type*} [Fintype N] [DecidableEq N]
    [Finite S] [Fintype I] [Finite J]

theorem scaledGeneratorSpan (U : Matrix N N ℚ_[p]) (e : N → ℤ) (D : I → ℤ)
    (v : J → I → N → ℚ_[p]) (t : I → N)
    (support : ∀ j i k, (U *ᵥ v j i) k ≠ 0 → e k = e (t i)) :
    (Submodule.span ℤ_[p] (Set.range fun j => ∑ i, (p : ℚ_[p]) ^ D i • v j i)).map
      ((Matrix.toLin' (diagonal (fun k => (p : ℚ_[p]) ^ (-e k)) * U)).restrictScalars ℤ_[p]) =
      Submodule.span ℤ_[p] (Set.range fun j =>
        ∑ i, (p : ℚ_[p]) ^ (D i - e (t i)) • (U *ᵥ v j i)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℤ_[p])
  apply congrArg Set.range
  funext j
  change Matrix.toLin' _ (∑ i, (p : ℚ_[p]) ^ D i • v j i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  funext k
  rw [Pi.smul_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hz : (U *ᵥ v j i) k = 0
  · rw [hz, mul_zero, mul_zero, mul_zero]
  rw [support j i k hz, ← mul_assoc, ← zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero), sub_eq_add_neg]

theorem stableScaledGenerators (U : Matrix N N ℚ_[p])
    (phase : ℕ → S) (e : ℕ → N → ℤ) (r : N → ℚ) (b : S → N → ℚ)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : ℕ → Submodule ℤ_[p] (N → ℚ_[p])) (v : S → J → I → N → ℚ_[p])
    (t : I → N) (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : S → I → ℚ)
    (nonneg : ∀ i, r (t i) ≤ ρ i)
    (depth : ∀ᶠ n in atTop, ∀ i, (D n i : ℚ) = ρ i * 2^n + β (phase n) i)
    (gen : ∀ᶠ n in atTop, L n = Submodule.span ℤ_[p]
      (Set.range fun j => ∑ i, (p : ℚ_[p]) ^ D n i • v (phase n) j i))
    (support : ∀ᶠ n in atTop, ∀ j i k, (U *ᵥ v (phase n) j i) k ≠ 0 → e n k = e n (t i))
    (W : Submodule ℤ_[p] (N → ℚ_[p])) (hw : (W : Set (N → ℚ_[p])) ∈ 𝓝 0)
    (inside : ∀ᶠ n in atTop, W ≤ (L n).map
      ((Matrix.toLin' (diagonal (fun k => (p : ℚ_[p]) ^ (-e n k)) * U)).restrictScalars ℤ_[p])) :
    ∃ F : S → Submodule ℤ_[p] (N → ℚ_[p]), ∀ᶠ n in atTop, (L n).map
      ((Matrix.toLin' (diagonal (fun k => (p : ℚ_[p]) ^ (-e n k)) * U)).restrictScalars ℤ_[p])
        = F (phase n) := by
  refine phaseSpanStable phase (fun s j i => U *ᵥ v s j i) (fun n i => D n i - e n (t i))
    (fun i => ρ i - r (t i)) (fun s i => β s i - b s (t i))
    (fun i => sub_nonneg.mpr (nonneg i)) ?_ _ ?_ W hw inside
  · filter_upwards [depth, law] with n hd he
    intro i
    rw [Int.cast_sub, hd, he]
    ring
  · filter_upwards [gen, support] with n hg hs
    rw [hg]
    exact scaledGeneratorSpan U (e n) (D n) (v (phase n)) t hs

end Q473Plus.Exact
