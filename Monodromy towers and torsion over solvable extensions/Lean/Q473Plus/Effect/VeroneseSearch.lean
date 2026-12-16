import Q473Plus.Effect.CanonicalExceptional
import Q473Plus.Effect.Search
namespace Q473Plus.Effect
open MvPolynomial
variable {K : Type} [Field K] {N D : Type} [Fintype N] [DecidableEq N] [Fintype D]
    {a : ℕ}

noncomputable def wordForm (u : (Fin a → N) → K) : MvPolynomial N K :=
  ∑ w : Fin a → N, C (u w) * ∏ i, X (w i)

theorem wordForm_degree (u : (Fin a → N) → K) : (wordForm u).IsHomogeneous a := by
  apply IsHomogeneous.sum
  intro w _
  apply IsHomogeneous.C_mul
  simpa using (IsHomogeneous.prod Finset.univ (fun i => (X (w i) : MvPolynomial N K))
    (fun _ => 1) (fun i _ => isHomogeneous_X _ _))

theorem wordForm_value (u : (Fin a → N) → K) (P : N → K) :
    (wordForm u).eval P = ∑ w, u w * ∏ i, P (w i) := by
  simp [wordForm,map_sum,map_prod]

def solveProducts [DecidableEq K] (A : Matrix D (Fin a → N) K)
    (enum : ℕ → ((Fin a → N) → K)) (onto : Function.Surjective enum)
    (sur : Function.Surjective A.mulVec) (b : D → K) :
    {u // A.mulVec u = b} :=
  let check := fun u => decide (A.mulVec u = b)
  have h : ∃ u, check u = true := by
    obtain ⟨u,hu⟩ := sur b
    exact ⟨u,decide_eq_true hu⟩
  let sol := certificate enum onto check h
  ⟨sol.val,of_decide_eq_true sol.property⟩

theorem evaluated_products (A : Matrix D (Fin a → N) K) (E : (D → K) →ₗ[K] K)
    (P : N → K) (ev : ∀ w, E (fun d => A d w) = ∏ i, P (w i))
    (u : (Fin a → N) → K) :
    (wordForm u).eval P = E (A.mulVec u) := by
  have eq : A.mulVec u = ∑ w, u w • (fun d => A d w) := by
    funext d
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [wordForm_value,eq,map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul,ev,smul_eq_mul]
end Q473Plus.Effect
