import Q484.Local.SumGridHeight
import Q484.Local.GroupFactorial
import Q484.Local.CorrectedArchMatrix

namespace Q484.Local
open NumberField MvPolynomial

theorem grouped_height {F G I V D W : Type*} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I]
    {t : G → ℕ} {c : ℕ} (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (raw : W → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (B n : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ht : ∀ g, t g ≤ n)
    (badFin : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (badInf : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mfin : G → FinitePlace F → ℝ) (Minf : G → InfinitePlace F → ℝ)
    (hmfin : ∀ g l, 0 < Mfin g l) (hminf : ∀ g l, 0 < Minf g l)
    (hcfin : ∀ g l, (badFin g l).card ≤ c) (hcinf : ∀ g l, (badInf g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := t g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (badInf g l) c h j‖ ≤ Y)
    (hvfin : ∀ g (l : FinitePlace F) h j,
      l (rowLagrange (rowNode F) (badFin g l) c h j - U g h j) ≤
        (l ((2 : F) ^ B))⁻¹ / Mfin g l)
    (hvinf : ∀ g (l : InfinitePlace F) h j,
      ‖rowLagrange (rowNode ℂ) (badInf g l) c h j - l.embedding (U g h j)‖ ≤ (Minf g l)⁻¹)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mfin g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ badFin g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Minf g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ badInf g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ a l) :
    let corr := fun g => reindexedCorrection (Equiv.refl (Fin (t g) × D)) (U g)
    (∀ (l : FinitePlace F) (u : W) i j (d : V →₀ ℕ),
      l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) ∧
    (∀ (l : InfinitePlace F) (u : W) i j (d : V →₀ ℕ),
      ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) := by
  have hblock (g : G) (u : W) (d : V →₀ ℕ) (i j : Fin (t g) × D) (h : i.1 ≠ j.1) :
      (raw u g i j).coeff d = 0 := by simp [block g u i j h]
  refine sumGrid_height idx U raw B n b a X Y hx hy ?_ ?_
  · intro l u g i j d
    exact corrected_finite_matrix_uniform (ht g) (fun _ : Unit => Equiv.refl (Fin (t g) × D))
      (U g) (fun _ w => raw w g) (badFin g) b (Mfin g) B (hmfin g) (hcfin g) (hvfin g)
      (fun _ => hblock g) (fun v _ => full g v) (fun v _ => reg g v) l () u i j d
  · intro l u g i j d
    exact corrected_arch_matrix (fun _ : Unit => Equiv.refl (Fin (t g) × D))
      (U g) (fun _ w => raw w g) (badInf g) a (Minf g) X Y hx hy (hminf g) (hcinf g)
      (hu g) (hl g) (hvinf g) (fun _ => hblock g) (fun v _ => full' g v)
      (fun v _ => reg' g v) l () u i j d

end Q484.Local
