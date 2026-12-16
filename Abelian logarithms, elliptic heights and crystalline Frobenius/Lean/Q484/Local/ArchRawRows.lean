import Q484.Local.CorrectedArchMatrix
import Q484.Arch.JointHeight

namespace Q484.Local
open NumberField MvPolynomial

/-- One polydisc estimate per row and infinite place. The index β includes
every wave and both internal block indices. Reordering is the only
dependence on the receiving place. A deleted entry may be zero. -/
theorem arch_raw_rows {F I D W S T σ β : Type*} [Field F] [NumberField F]
    [Fintype T] {t d N J : ℕ}
    (e : W → I ≃ Fin t × D) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : InfinitePlace F → Finset (Fin t)) (a M : InfinitePlace F → ℝ)
    (q : Fin t → β → MvPolynomial σ F)
    (jet : Fin t → β → (Fin d → ℕ) → MvPolynomial T F)
    (index : S → D → D → β) (order : S → D → D → Fin d → ℕ)
    (horder : ∀ u k n, (∑ j, order u k n j) ≤ J)
    (entry : ∀ w u i k n,
      shift w u ((e w).symm (i,k)) ((e w).symm (i,n)) = 0 ∨
      shift w u ((e w).symm (i,k)) ((e w).symm (i,n)) =
        jet i (index u k n) (order u k n))
    (R B r : InfinitePlace F → Fin t → ℝ)
    (hR : ∀ l i, 1 ≤ R l i) (hr : ∀ l i, 0 < r l i) (hr' : ∀ l i, r l i ≤ 1)
    (hd : ∀ i b, (q i b).totalDegree ≤ N)
    (hm : ∀ (l : InfinitePlace F) i b,
      (∑ j ∈ (q i b).support, ‖l.embedding ((q i b).coeff j)‖) ≤ B l i)
    (z : InfinitePlace F → Fin t → β → (T → ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ l i b (v : T → ℂ) (w : Fin d → ℂ), (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖w j‖ = 1) → ∀ j, ‖z l i b v w j‖ ≤ R l i)
    (hs : ∀ (l : InfinitePlace F) i b (v : T → ℂ) (w : Fin d → ℂ),
      (∀ j, ‖v j‖ = 1) → (∀ j, ‖w j‖ = 1) →
      HasSum (fun k => eval v (MvPolynomial.map l.embedding (jet i b k)) *
        (r l i : ℂ) ^ (∑ j, k j) * ∏ j, w j ^ k j)
        (eval (z l i b v w) (MvPolynomial.map l.embedding (q i b))))
    (hM : ∀ l, 0 < M l)
    (full : ∀ l i, B l i * R l i ^ N / r l i ^ J ≤ M l)
    (regular : ∀ l i, i ∉ bad l → B l i * R l i ^ N / r l i ^ J ≤ (2 : ℝ) ^ a l) :
    let A := fun (w : W) (u : S) (j : T →₀ ℕ) =>
      ((shift w u).map (fun p => p.coeff j)).submatrix (e w).symm (e w).symm
    (∀ (l : InfinitePlace F) w u j i k n, ‖l.embedding (A w u j (i,k) (i,n))‖ ≤ M l) ∧
    (∀ (l : InfinitePlace F) w u j i, i ∉ bad l → ∀ k n,
      ‖l.embedding (A w u j (i,k) (i,n))‖ ≤ (2 : ℝ) ^ a l) := by
  intro A
  have bound (l : InfinitePlace F) (w : W) (u : S) (j : T →₀ ℕ) (i : Fin t) (k n : D)
      (L : ℝ) (hL : 0 ≤ L) (cost : B l i * R l i ^ N / r l i ^ J ≤ L) :
      ‖l.embedding (A w u j (i,k) (i,n))‖ ≤ L := by
    simp only [A, Matrix.submatrix_apply, Matrix.map_apply]
    rcases entry w u i k n with he | he
    · rw [he]; simpa using hL
    · rw [he]
      exact (Q484.Arch.joint_jet_coeff (J := J) l.embedding (q i) (hR l i) (hr l i)
        (hr' l i) (hd i) (hm l i) (z l i) (hz l i) (jet i) (hs l i)
        (index u k n) (order u k n) (horder u k n) j).trans cost
  exact ⟨fun l w u j i k n => bound l w u j i k n _ (hM l).le (full l i),
    fun l w u j i hi k n => bound l w u j i k n _ (by positivity) (regular l i hi)⟩

end Q484.Local

