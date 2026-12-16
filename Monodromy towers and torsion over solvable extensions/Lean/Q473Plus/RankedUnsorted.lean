import Q473Plus.RankedNormalized
import Mathlib.Data.Fin.Tuple.Sort
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology
variable {p g d : ℕ} [Fact p.Prime]

theorem ranked_unsorted (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (pos : ∀ j, 0 ≤ r j)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin (2*g) → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    RankedSpectrum i.variety p (Fintype.card {j // 0 < r j}) := by
  let σ := Tuple.sort r
  let f : (Fin (2*g) → ℚ_[p]) →ₗ[ℤ_[p]] (Fin (2*g) → ℚ_[p]) :=
    { toFun := fun x => x ∘ σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inv : U.submatrix σ (Equiv.refl _) * A.submatrix (Equiv.refl _) σ = 1 := by
    rw [submatrix_mul_equiv, ua, submatrix_one_equiv]
  have card : Fintype.card {j // 0 < r j} = Fintype.card {j // 0 < (r ∘ σ) j} :=
    Fintype.card_congr (Equiv.subtypeEquiv σ (fun _ => Iff.rfl)).symm
  rw [card]
  apply ranked_normalized analytic i _ _ inv phase hq cycle
    (fun n => e n ∘ σ) (r ∘ σ) (fun s => b s ∘ σ) (Tuple.monotone_sort r)
    (fun j => pos (σ j)) (law.mono fun _ hn j => hn (σ j)) (fun s => (L s).map f)
  filter_upwards [norm] with n hn
  conv_rhs => rw [← hn, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change (diagonal (fun j => (p : ℚ_[p]) ^ (-e n (σ j))) * U.submatrix σ (Equiv.refl _)) *ᵥ x =
    ((diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U) *ᵥ x) ∘ σ
  rw [← mulVec_mulVec, ← mulVec_mulVec, submatrix_mulVec_equiv]
  funext j
  simp [Matrix.mulVec_diagonal, Function.comp]
end Q473Plus
