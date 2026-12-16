import Q484.Tensor.UniformWave

namespace Q484.Local
open Q484.Tensor MvPolynomial NumberField
open scoped NumberField

variable {I R V : Type}

/-- The displacement of the central torsion label may depend on the
integer row. The other torsion columns retain their labels. -/
def markingGridShear {J T U : Type} [AddCommGroup T] (offset : J → T) :
    Equiv.Perm (J × T × U) where
  toFun q := (q.1, q.2.1 - offset q.1, q.2.2)
  invFun q := (q.1, q.2.1 + offset q.1, q.2.2)
  left_inv := by rintro ⟨j,t,u⟩; simp
  right_inv := by rintro ⟨j,t,u⟩; simp

/-- The permutation takes a marked label to the zero-marking label.
Both axes use the same permutation at the given place. -/
def waveShear (π : Equiv.Perm I) (M : Matrix I I R) : Matrix I I R :=
  M.submatrix π π

theorem waveShear_mul [Fintype I] [Semiring R] (π : Equiv.Perm I)
    (M N : Matrix I I R) :
    waveShear π M * waveShear π N = waveShear π (M * N) := by
  ext i j
  exact Equiv.sum_comp π (fun k => M (π i) k * N k (π j))

variable [Fintype I] {F : Type} [Field F]

theorem waveShear_coeff (π : Equiv.Perm I)
    (M : Matrix I I (MvPolynomial V F)) (N : Matrix I I F) (d : V →₀ ℕ) :
    (waveShear π M).map (fun q => q.coeff d) * waveShear π N =
      waveShear π (M.map (fun q => q.coeff d) * N) :=
  waveShear_mul π (M.map (fun q => q.coeff d)) N

theorem waveShear_polynomial (π : Equiv.Perm I)
    (M : Matrix I I (MvPolynomial V F)) (N : Matrix I I F) :
    waveShear π M * (waveShear π N).map C = waveShear π (M * N.map C) :=
  waveShear_mul π M (N.map C)

variable [NumberField F]

/-- Transfer the three coefficient hypotheses of uniformWave. The bounds
may depend on the measuring place but are common to all receiving places. -/
theorem waveShearBounds {m₀ s₀ : ℕ} (y : ℝ) (s : Finset (Ideal (𝓞 F)))
    (π : Ideal (𝓞 F) → Equiv.Perm I)
    (shift : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    (correction : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (degree : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (shift u.1.1 u.1.2 i j).totalDegree ≤ degree)
    (hfin : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      l ((((shift u.1.1 u.1.2).map (fun q => q.coeff d)) *
        correction u.1.1 u.1.2 : Matrix I I F) i j) ≤ b l)
    (hinf : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      ‖l.embedding ((((shift u.1.1 u.1.2).map (fun q => q.coeff d)) *
        correction u.1.1 u.1.2 : Matrix I I F) i j)‖ ≤ a l) :
    (∀ (v : ↥s) (u : waveDomain m₀ s₀ y) i j,
      (waveShear (π v.val) (shift u.1.1 u.1.2) i j).totalDegree ≤ degree) ∧
    (∀ (l : FinitePlace F) (v : ↥s) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      l (((waveShear (π v.val) (shift u.1.1 u.1.2)).map (fun q => q.coeff d) *
        waveShear (π v.val) (correction u.1.1 u.1.2) : Matrix I I F) i j) ≤ b l) ∧
    (∀ (l : InfinitePlace F) (v : ↥s) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      ‖l.embedding (((waveShear (π v.val) (shift u.1.1 u.1.2)).map (fun q => q.coeff d) *
        waveShear (π v.val) (correction u.1.1 u.1.2) : Matrix I I F) i j)‖ ≤ a l) := by
  refine ⟨fun v u i j => hdeg u (π v.val i) (π v.val j), ?_, ?_⟩
  · intro l v u i j d
    rw [waveShear_coeff]
    exact hfin l u (π v.val i) (π v.val j) d
  · intro l v u i j d
    rw [waveShear_coeff]
    exact hinf l u (π v.val i) (π v.val j) d

end Q484.Local
