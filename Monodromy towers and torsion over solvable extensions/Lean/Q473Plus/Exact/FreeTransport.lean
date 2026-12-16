import Q473Plus.Exact.LogProjection
import Q473Plus.Exact.FormalInverse
import Mathlib.Algebra.FreeAlgebra
namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A D : Type} [Ring A] [Algebra ℚ_[p] A]
    [Ring D] [Algebra ℚ_[p] D]

theorem letter_map (f : A →ₐ[ℚ_[p]] D) (x y : A) (a : DynkinLetter) :
    f (a.eval x y) = a.eval (f x) (f y) := by
  cases a <;> simp [DynkinLetter.eval]

theorem polynomial_map (f : A →ₐ[ℚ_[p]] D) (x y : A) {n : ℕ}
    (u : LiePolynomial ℚ_[p] n) : f (u.eval x y) = u.eval (f x) (f y) := by
  induction u <;> simp_all only [LiePolynomial.eval,letter_map,map_zero,map_add,map_smul,map_mul,map_sub]

theorem block_map (f : A →ₐ[ℚ_[p]] D) (x y : A) {n : ℕ}
    (w : BlockWord n) : f (rawBlock p x y w) = rawBlock p (f x) (f y) w := by
  simp [rawBlock,map_smul,map_list_prod,List.map_map,Function.comp_def,letter_map]

theorem log_map (f : A →ₐ[ℚ_[p]] D) (x y : A) (a : ExpWord) (n : ℕ) :
    f (rawLog p a x y n) = rawLog p a (f x) (f y) n := by
  simp [rawLog,map_smul,map_list_sum,List.map_map,Function.comp_def,block_map]

def FreeLog (p : ℕ) [Fact p.Prime] (a : ExpWord) (n : ℕ) : Prop :=
  ∃ u : LiePolynomial ℚ_[p] n, rawLog p a (FreeAlgebra.ι ℚ_[p] false)
    (FreeAlgebra.ι ℚ_[p] true) n = u.eval (FreeAlgebra.ι ℚ_[p] false) (FreeAlgebra.ι ℚ_[p] true)

theorem transport_free_log {a : ExpWord} {n : ℕ} (h : FreeLog p a n) :
    HomogeneousLog p a n := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  intro V _ _ x y
  have e := congrArg (FreeAlgebra.lift ℚ_[p] (fun b : Bool => if b then y else x)) hu
  rw [log_map,polynomial_map] at e
  simpa using e
end Q473Plus.Exact
