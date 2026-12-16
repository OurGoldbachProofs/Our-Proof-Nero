import Q484.Arch.GridEvaluation
import Q484.Tensor.UniformWave

namespace Q484.Local
open Q484.Arch Q484.Tensor MvPolynomial NumberField

variable {F V I : Type} [Field F] [NumberField F] {d t J : ℕ}

theorem polyGridFiniteBound (S : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (a : Fin t → (Fin d → ℕ) → MvPolynomial V F) (l : FinitePlace F)
    (x : Fin t) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J → ∀ e, l ((a x k).coeff e) ≤ B)
    (e : V →₀ ℕ) (m n : ↥S) :
    l ((polyGridJet S a (x,m) (x,n)).coeff e) ≤ B := by
  simp only [polyGridJet, Matrix.of_apply, ite_true]
  split
  · exact ha _ ((Finset.sum_le_sum (fun i _ => Nat.sub_le (m.val i) (n.val i))).trans
      (hj m.val m.property)) e
  · simpa using hB

theorem gridFiniteRows {m₀ s₀ : ℕ} (y : ℝ) (S : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ S, (∑ i, k i) ≤ J) (idx : I ≃ Fin t × ↥S)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → Fin t → (Fin d → ℕ) → MvPolynomial V F)
    (degree : ℕ) (bad : FinitePlace F → Finset (Fin t)) (Mf b : FinitePlace F → ℝ)
    (hm : ∀ l, 0 < Mf l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree)
    (hf : ∀ l : FinitePlace F, ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      ∀ e, l ((jet u.1.1 u.1.2 i k).coeff e) ≤ Mf l)
    (hg : ∀ l : FinitePlace F, ∀ (u : waveDomain m₀ s₀ y) i, i ∉ bad l →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e, l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ b l) :
    let raw := fun q z => (polyGridJet S (jet q z)).submatrix idx idx
    (∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree) ∧
    (∀ (u : waveDomain m₀ s₀ y) (i j : Fin t × ↥S), i.1 ≠ j.1 →
      raw u.1.1 u.1.2 (idx.symm i) (idx.symm j) = 0) ∧
    (∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) e i k n,
      l ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff e) ≤ Mf l) ∧
    (∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) e i, i ∉ bad l → ∀ k n,
      l ((raw u.1.1 u.1.2 (idx.symm (i,k)) (idx.symm (i,n))).coeff e) ≤ (2 : ℝ) ^ b l) := by
  intro raw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u i j
    simp only [raw, Matrix.submatrix_apply, polyGridJet, Matrix.of_apply]
    split_ifs
    · exact hd u _ _ ((Finset.sum_le_sum (fun a _ =>
        Nat.sub_le ((idx i).2.val a) ((idx j).2.val a))).trans
        (hj (idx i).2.val (idx i).2.property))
    all_goals simp
  · intro u i j h
    simp [raw, polyGridJet, h]
  · intro l u e i k n
    simp only [raw, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact polyGridFiniteBound S hj _ l i (hm l).le (hf l u i) e k n
  · intro l u e i hi k n
    simp only [raw, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact polyGridFiniteBound S hj (jet u.1.1 u.1.2) l i (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (b l)) (hg l u i hi) e k n

end Q484.Local

