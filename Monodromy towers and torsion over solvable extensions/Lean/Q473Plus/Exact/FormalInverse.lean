import Q473Plus.Exact.MultilinearInverse
import Q473Plus.Exact.ProjectedCoefficient
namespace Q473Plus.Exact
open Finset FormalMultilinearSeries NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem formal_inverse [CompleteSpace A] (f : ℕ → A) (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (zero : Q.coeff 0 = 0) (expansion : (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] f)
    (n : ℕ) : Q.coeff n = logCoefficient p f n := by
  have h := reverse_series Q zero
  rw [expansion] at h
  have e := scalar_comp (scalarLog p) (coefficientSeries ℚ_[p] f) n
  rw [h,show (coefficientSeries ℚ_[p] f).coeff = f from funext (coefficientSeries_coeff f)] at e
  rw [e,logCoefficient]
  have eq : range (n+1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [eq,Finset.sum_insert (by simp),scalarLog,if_pos rfl,zero_smul,zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have ne := (mem_Icc.mp hk).1
  simp [scalarLog,show k ≠ 0 by omega]

theorem dynkin_of_projection [Module ℤ_[p] A] [CompleteSpace A]
    (hr : 0 < (expSeries ℚ_[p] A).radius) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (projection : ∀ (a : ExpWord) (x y : A) n, 3 ≤ n →
      logCoefficient p (a.series p x y) n = projectedCoefficient B a x y n) :
    formalDynkin hr B :=
  projected_dynkin hr B (fun f Q hz he n _ => formal_inverse f Q hz he n) projection
end Q473Plus.Exact
