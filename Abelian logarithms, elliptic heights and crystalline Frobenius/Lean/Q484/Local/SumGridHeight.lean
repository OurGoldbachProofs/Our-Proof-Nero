import Q484.Local.SumGrid
import Q484.Local.ReindexCorrection

namespace Q484.Local
open NumberField MvPolynomial

theorem sumGrid_height {F G I V D W : Type*} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I]
    {t : G → ℕ} {c : ℕ} (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (raw : W → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (B n : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let corr := fun g => reindexedCorrection (Equiv.refl (Fin (t g) × D)) (U g)
    (∀ (l : FinitePlace F) (u : W) g i j (d : V →₀ ℕ),
      l (((raw u g).map (fun q => q.coeff d) * corr g) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) →
    (∀ (l : InfinitePlace F) (u : W) g i j (d : V →₀ ℕ),
      ‖l.embedding (((raw u g).map (fun q => q.coeff d) * corr g) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) →
    (∀ (l : FinitePlace F) (u : W) i j (d : V →₀ ℕ),
      l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) ∧
    (∀ (l : InfinitePlace F) (u : W) i j (d : V →₀ ℕ),
      ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) := by
  intro corr hfin hinf
  constructor
  · intro l u i j d
    rw [sumGrid_coeff, sumGrid_mul]
    refine sumGrid_entry idx _ (fun z => l z ≤
      max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹))
      ?_ (fun g k r => hfin l u g k r d) i j
    rw [map_zero]
    exact le_trans (inv_nonneg.mpr (NonnegHomClass.apply_nonneg l _)) (le_max_left _ _)
  · intro l u i j d
    rw [sumGrid_coeff, sumGrid_mul]
    refine sumGrid_entry idx _ (fun z => ‖l.embedding z‖ ≤
      (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)))
      ?_ (fun g k r => hinf l u g k r d) i j
    rw [map_zero, norm_zero]
    positivity

end Q484.Local

