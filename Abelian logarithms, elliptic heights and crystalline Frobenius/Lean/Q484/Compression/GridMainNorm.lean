import Q484.Compression.ModeNorm
import Q484.Compression.GridLabels

namespace Q484.Compression
open Q484.Tensor
open scoped Classical

variable {J ι L η P : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
  [Fintype P] [DecidableEq P]

theorem grid_main_norm (I : Type*) [DecidableEq I] (n : ι → ℕ) [∀ i, NeZero (n i)]
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (terms : List (ℂ × List L)) (B D : ℝ) (C : L → η → ℝ)
    (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hcoeff : ∀ l k, k ∈ indices l → ∀ j, ‖c l k j‖ ≤ 1)
    (hq : ∀ l k, k ∈ indices l → ∀ x y, ‖Q l k x y‖ ≤ C l k)
    (hs : ∀ l, (∑ k ∈ indices l, C l k) ≤ B)
    (hc : (terms.map fun t => ‖t.1‖ * ((Fintype.card P : ℝ)^t.2.length *
      B^(t.2.length+1))).sum ≤ D) :
    let A := AddChar (faceBox n) ℂ
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift n (δ l k j)))
    ∀ x y, ‖repeatedBlock I (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l,
        (∏ j, v l k j (a j)) • Q l k) terms)) x y‖ ≤ D := by
  intro A v
  refine mode_norm I _ terms B D hB hD ?_ hc
  intro l a x y
  refine (mode_letter_norm (indices l) (fun k => ∏ j, v l k j (a j))
    (Q l) (C l) ?_ (hq l) x y).trans (hs l)
  intro k hk
  rw [norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (g := fun _ : J => (1 : ℝ))
    (fun _ _ => norm_nonneg _) ?_) (by simp)
  intro j _
  unfold v
  rw [norm_mul, AddChar.norm_apply, mul_one]
  exact hcoeff l k hk j

end Q484.Compression

