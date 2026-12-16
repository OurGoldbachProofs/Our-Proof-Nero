import Q484.Local.ReindexCorrection
import Q484.Local.ArchCorrection

namespace Q484.Local
open NumberField MvPolynomial

variable {F I D W S T : Type*} [Field F] [NumberField F] [Fintype I]
  [Fintype D] [DecidableEq D] {t c : ℕ}

theorem corrected_arch_matrix (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : InfinitePlace F → Finset (Fin t)) (a M : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hu : ∀ i h, ‖rowVandermonde (rowNode (s := t) ℂ) c i h‖ ≤ X)
    (hl : ∀ l h j, ‖rowLagrange (rowNode ℂ) (bad l) c h j‖ ≤ Y)
    (hv : ∀ l h j, ‖rowLagrange (rowNode ℂ) (bad l) c h j - l.embedding (V h j)‖ ≤ (M l)⁻¹) :
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : InfinitePlace F) w u d i k n, ‖l.embedding (A w u d (i,k) (i,n))‖ ≤ M l) →
    (∀ (l : InfinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      ‖l.embedding (A w u d (i,k) (i,n))‖ ≤ (2 : ℝ) ^ a l) →
    ∀ (l : InfinitePlace F) w u i j (d : T →₀ ℕ),
      ‖l.embedding (((shift w u).map (fun q => q.coeff d) *
        reindexedCorrection (e w) V : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)) := by
  intro A block hfull hreg l w u i j d
  have hblock : ∀ i j : Fin t × D, i.1 ≠ j.1 →
      (A w u d).map l.embedding i j = 0 := by
    intro i j h
    rw [Matrix.map_apply, block w u d i j h, map_zero]
  have h := arch_correction_bound (rowNode ℂ) rowNode_injective (bad l) (hc l)
    (V.map l.embedding) ((A w u d).map l.embedding) hblock X Y ((2 : ℝ) ^ a l)
    (M l) hx hy (by positivity) (hm l) hu (hl l) (hv l) (hfull l w u d)
    (hreg l w u d) ((e w i).1) ((e w j).1) ((e w i).2) ((e w j).2)
  rw [reindexedCorrection_mul]
  have hentry (k j : Fin t × D) :
      l.embedding ((1 - rowTensor D (rowVandermonde (rowNode (s := t) F) c * V) :
        Matrix (Fin t × D) (Fin t × D) F) k j) =
      (1 - rowTensor D (rowVandermonde (rowNode (s := t) ℂ) c * V.map l.embedding) :
        Matrix (Fin t × D) (Fin t × D) ℂ) k j := by
    simp [Matrix.sub_apply, Matrix.one_apply, rowTensor, Matrix.mul_apply,
      rowVandermonde, rowNode, apply_ite l.embedding]
  change ‖((A w u d).map l.embedding * (1 - rowTensor D (rowVandermonde (rowNode (s := t) ℂ) c * V.map l.embedding)) : Matrix (Fin t × D) (Fin t × D) ℂ) (e w i) (e w j)‖ ≤ _ at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hentry]; rfl

end Q484.Local

