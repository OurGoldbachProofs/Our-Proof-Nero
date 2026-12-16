import Q473Plus.Exact.ActionGenerators
import Q473Plus.Exact.StableImage

namespace Q473Plus.Exact
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [TopologicalSpace V] [ContinuousSMul ℚ_[p] V]
    {S I J K : Type*} [Finite S] [Fintype I] [Finite J] [Finite K]

theorem phaseActionStable (phase : ℕ → S)
    (F : S → J → I → Module.End ℤ_[p] V) (v : K → V)
    (f : ℕ → J → Module.End ℤ_[p] V) (P : ℕ → Module.End ℚ_[p] V)
    (D T : ℕ → I → ℤ)
    (basis : ∀ᶠ n in atTop, ∀ j k,
      f n j (v k) = ∑ i, (p : ℚ_[p]) ^ (D n i) • F (phase n) j i (v k))
    (scale : ∀ᶠ n in atTop, ∀ j k i,
      P n (F (phase n) j i (v k)) =
        (p : ℚ_[p]) ^ (-T n i) • F (phase n) j i (v k))
    (r : I → ℚ) (b : S → I → ℚ) (hr : ∀ i, 0 ≤ r i)
    (law : ∀ᶠ n in atTop, ∀ i, ((D n i - T n i : ℤ) : ℚ) =
      r i * 2^n + b (phase n) i)
    [IsScalarTower ℤ_[p] ℚ_[p] V]
    (U : Submodule ℤ_[p] V) (hu : (U : Set V) ∈ 𝓝 (0 : V))
    (inside : ∀ᶠ n in atTop, U ≤ (actionLattice (Submodule.span ℤ_[p] (Set.range (f n)))
      (Submodule.span ℤ_[p] (Set.range v))).map ((P n).restrictScalars ℤ_[p])) :
    ∃ B : S → Submodule ℤ_[p] V, ∀ᶠ n in atTop,
      (actionLattice (Submodule.span ℤ_[p] (Set.range (f n)))
        (Submodule.span ℤ_[p] (Set.range v))).map ((P n).restrictScalars ℤ_[p]) =
          B (phase n) := by
  refine phaseSpanStable phase (fun s (t : J × K) i => F s t.1 i (v t.2))
    (fun n i => D n i - T n i) r b hr law _ ?_ U hu inside
  filter_upwards [basis,scale] with n hn hs
  rw [actionGeneratorSpan]
  congr 2
  funext t
  change P n (f n t.1 (v t.2)) = _
  rw [hn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hs, smul_smul, ← zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero),sub_eq_add_neg]

end Q473Plus.Exact
