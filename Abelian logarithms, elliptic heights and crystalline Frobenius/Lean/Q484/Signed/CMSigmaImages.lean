import Q484.Signed.CMGridImages
import Q484.Signed.CMSigmaLog

namespace Q484.Signed
open Q484.Crystal Q484.Height

/-- On each finite subfamily the denominator and sigma identities
are used only on basis points and within-block sums. -/
theorem cm_sigma_images {I F L : Type} {ι G : I → Type}
    [∀ i, AddCommGroup (G i)] [Field F] [Field L] [Algebra F L]
    [CharZero F] [CharZero L] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F L]
    [Fintype (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    (log : L → L) (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    (D S R d s e q : ∀ i, G i → L) (l μ : I → F) (n : I → ℕ)
    (v : ∀ i, ι i → G i) (H : ∀ i, Sym2 (ι i) → L)
    (J : Sym2 (Σ i, ι i) → L)
    (hH : ∀ i j k, H i s(j,k) =
      heightPolar (fun w => 2 * log (d i w / s i w)) (v i j) (v i k))
    (hJ : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) =
      heightPolar (fun w => 2 * log (D i w / S i w)) (v i j) (v i k))
    (hq : ∀ i j k, q i (v i j + v i k) = q i (v i j) + q i (v i k))
    (data : ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      D i w ≠ 0 ∧ S i w ≠ 0 ∧ R i w ≠ 0 ∧ d i w ≠ 0 ∧ s i w ≠ 0 ∧ e i w ≠ 0 ∧
      D i w ^ 2 = R i w * d i w ^ (2 * n i) ∧
      S i w ^ 2 = R i w * s i w ^ (2 * n i) * e i w ∧
      log (e i w) = -algebraMap F L (l i) * algebraMap F L (μ i) * q i w ^ 2)
    (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (Q t : (Σ i, ι i) → L) (g : Sym2 (Σ i, ι i) → L)
    (hQ : ∀ i j, Q ⟨i,j⟩ = algebraMap F L (l i) * q i (v i j))
    (a b : Sym2 (Σ i, ι i) → (Σ i, ι i)) (c : F)
    (formula : ∀ z, J z = g z - t (a z) * Q (b z) -
      algebraMap F L c * Q (a z) * Q (b z))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (levels : HasMarkedGrids U (packMarks Q t g)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1 ∘ v z.1) (H z.1) z.2) := by
  have hh := cm_sigma_grid_entries log hm D S R d s e q l μ n v H J hH hJ hq data
  exact cm_images_of_grids l (fun i => (n i : F)) μ hl
    (fun i => Nat.cast_ne_zero.mpr (hn i)) (fun i => q i ∘ v i) H Q t g J hQ hh
    a b c formula U levels

end Q484.Signed
