import Q484.Local.CorrectedArchMatrix
import Q484.Tensor.Joint

namespace Q484.Criterion
open NumberField MvPolynomial Q484.Local
open scoped Classical

theorem correctedProductMass {F I T : Type*} [Field F] [NumberField F] [Fintype I] [Fintype T]
    (shift : Matrix I I (MvPolynomial T F)) (corr : Matrix I I F)
    (degree : ℕ) (hd : ∀ i j, (shift i j).totalDegree ≤ degree)
    (τ : F →ₐ[ℚ] ℂ) (B : ℝ) (hb : 0 ≤ B)
    (he : ∀ i j (d : T →₀ ℕ), ‖(InfinitePlace.mk τ.toRingHom).embedding
      ((shift.map (fun q => q.coeff d) * corr : Matrix I I F) i j)‖ ≤ B) (i j : I) :
    let p := (shift * corr.map (C : F →+* MvPolynomial T F)) i j
    p.totalDegree ≤ degree ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
      ((degree : ℝ) + 1)^Fintype.card T * B := by
  intro p
  have hp : p.totalDegree ≤ degree := by
    unfold p
    rw [Matrix.mul_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [Matrix.map_apply, totalDegree_C, Nat.add_zero]
    exact hd i k
  have hc : (p.support.card : ℝ) ≤ ((degree : ℝ) + 1)^Fintype.card T := by
    exact_mod_cast Q484.Tensor.joint_support_card p hp
  have ht (d : T →₀ ℕ) : ‖τ (p.coeff d)‖ ≤ B := by
    have hmul (q : MvPolynomial T F) (z : F) : (q * C z).coeff d = q.coeff d * z := by
      rw [mul_comm, coeff_C_mul, mul_comm]
    have h := he i j d
    rw [InfinitePlace.norm_embedding_eq] at h
    simp only [p, Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hmul] at h ⊢
    exact h
  refine ⟨hp, (Finset.sum_le_sum (s := p.support) (fun e _ => ht e)).trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb

variable {F I D W S T : Type*} [Field F] [NumberField F] [Fintype I]
  [Fintype D] [DecidableEq D] {t c : ℕ}

theorem correctedArchMass [Fintype T] (degree : ℕ) (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : InfinitePlace F → Finset (Fin t)) (a M : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hu : ∀ i h, ‖rowVandermonde (rowNode (s := t) ℂ) c i h‖ ≤ X)
    (hl : ∀ l h j, ‖rowLagrange (rowNode ℂ) (bad l) c h j‖ ≤ Y)
    (hv : ∀ l h j, ‖rowLagrange (rowNode ℂ) (bad l) c h j - l.embedding (V h j)‖ ≤ (M l)⁻¹) :
    (∀ w u i j, (shift w u i j).totalDegree ≤ degree) →
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : InfinitePlace F) w u d i k n, ‖l.embedding (A w u d (i,k) (i,n))‖ ≤ M l) →
    (∀ (l : InfinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      ‖l.embedding (A w u d (i,k) (i,n))‖ ≤ (2 : ℝ) ^ a l) →
    ∀ (τ : F →ₐ[ℚ] ℂ) w u i j,
      let p := (shift w u * (reindexedCorrection (e w) V).map (C : F →+* MvPolynomial T F)) i j
      let l := InfinitePlace.mk τ.toRingHom
      p.totalDegree ≤ degree ∧ ∑ d ∈ p.support, ‖τ (p.coeff d)‖ ≤
        ((degree : ℝ) + 1)^Fintype.card T *
          ((2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) := by
  intro hd A block full reg τ w u i j
  exact correctedProductMass (shift w u) (reindexedCorrection (e w) V) degree (hd w u)
    τ _ (by positivity)
    (corrected_arch_matrix e V shift bad a M X Y hx hy hm hc hu hl hv block full reg
      (InfinitePlace.mk τ.toRingHom) w u) i j

end Q484.Criterion
