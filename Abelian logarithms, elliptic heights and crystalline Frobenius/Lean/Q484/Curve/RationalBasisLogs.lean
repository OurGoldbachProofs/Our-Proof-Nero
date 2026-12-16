import Q484.Rank.AffineIndependent
import Q484.Rank.Tensor
import Q484.Curve.MultiFactorFixedIndependent

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped Classical CategoryTheory.MonObj TensorProduct

theorem independentClearIntegers {K L S : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] [Fintype S] (x y : S → L) (n : S → ℤ)
    (hn : ∀ i, n i ≠ 0) (he : ∀ i, y i = n i • x i) (hy : AlgebraicIndependent K y) :
    AlgebraicIndependent K x := by
  let c := fun i => (n i : K)
  have hc : ∀ i, c i ≠ 0 := fun i => Int.cast_ne_zero.mpr (hn i)
  have h : Matrix.diagonal (fun i => (c i)⁻¹) * Matrix.diagonal c = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hc, Matrix.diagonal_one]
  have eq : (fun i => ∑ j, algebraMap K L (Matrix.diagonal (fun i => (c i)⁻¹) i j) * y j) = x := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp [c, he, zsmul_eq_mul, hn]
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · simp
  rw [← eq]
  exact linear_generic _ _ h y hy

theorem rationalBasisRepresentatives {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [Module ℚ M] (e : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] M) (b : M) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : G, e (rationalTensor G x) = n • b := by
  obtain ⟨n,hn,x,hx⟩ := rationalTensor_denominator (e.symm b)
  exact ⟨n,hn,x,by rw [← hx,map_zsmul,e.apply_symm_apply]⟩

variable {K L J : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Fintype J] (A : J → AbelianVariety K) (r d : J → ℕ)
  (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
  {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
  [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]

theorem rationalBasisLogs (P : ∀ j, Basis (Fin (r j)) (D j) (V j))
    (v : ∀ j, (A j).points →+ V j)
    (log : ∀ j, (A j).points →+ (Fin (d j) → L))
    (localLog : ∀ j, V j →+ (Fin (d j) → L))
    (rep : ∀ j i, ∃ n : ℤ, n ≠ 0 ∧ ∃ y : (A j).points,
      (∀ σ : G, σ • y = y) ∧ v j y = n • P j i ∧ log j y = localLog j (v j y))
    (joint : ∀ x : ∀ j, Fin (r j) → (A j).points,
      (∀ j i (σ : G), σ • x j i = x j i) →
      (∀ j, LinearIndependent (D j) (fun i => v j (x j i))) →
      AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) => log s.1 (x s.1 s.2.1) s.2.2)) :
    AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) =>
      localLog s.1 (P s.1 s.2.1) s.2.2) := by
  choose n hn y fixed hy hlog using rep
  have hi (j) : LinearIndependent (D j) (fun i => v j (y j i)) := by
    let u : Fin (r j) → (D j)ˣ := fun i => Units.mk0 (n j i : D j) (Int.cast_ne_zero.mpr (hn j i))
    have eq : (fun i => v j (y j i)) = u • (P j : Fin (r j) → V j) := by
      funext i
      change v j (y j i) = (n j i : D j) • P j i
      rw [hy, Int.cast_smul_eq_zsmul]
    rw [eq]
    exact (P j).linearIndependent.units_smul u
  refine independentClearIntegers _ _ (fun s => n s.1 s.2.1) (fun s => hn _ _) ?_ (joint y fixed hi)
  intro s
  rw [hlog,hy,map_zsmul]
  rfl

end Q484.Curve
