import Q484.Compression.BoxAction
import Q484.Compression.FullMonotone

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m K J : ℕ)

theorem box_inverse (A B : Matrix σ σ ℂ)
    (fixing : ∀ x ∈ full, linearFormSub A x = X x) (h : B * A = 1) :
    boxMatrix full m K (subEnd A) * boxMatrix full m K (subEnd B) = 1 := by
  rw [box_sub_left full m K A fixing]
  ext i j
  let e := ExponentBox.inclusion full m K
  change (aeval (linearFormSub A)
    (aeval (linearFormSub B) (monomial (e j) (1 : ℂ)))).coeff (e i) = _
  rw [← AlgHom.comp_apply, linearSub_cancel B A h, AlgHom.id_apply,
    coeff_monomial, Matrix.one_apply]
  simp [e.injective.eq_iff, eq_comm]

theorem box_preserves_projection (A : Matrix σ σ ℂ)
    (fixing : ∀ x ∈ full, linearFormSub A x = X x) :
    let P : Matrix (ExponentBox full m K) (ExponentBox full m K) ℂ :=
      properProjection (fun i => blockDegree fullᶜ i.val) J
    let C := boxMatrix full m K (subEnd A)
    P * C * P = C * P := by
  intro P C
  ext i j
  simp only [P, properProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : blockDegree fullᶜ j.val < J
  · by_cases hi : blockDegree fullᶜ i.val < J
    · simp [hi]
    · have hz : C i j = 0 := by
        by_contra hn
        exact hi ((properDegree_antitone (A := A) (full := full)
          (d := j.val) (e := i.val) fixing hn).trans_lt hj)
      simp [hz]
  · simp [hj]

theorem box_truncated_conjugation (A B : Matrix σ σ ℂ)
    (fa : ∀ x ∈ full, linearFormSub A x = X x)
    (fb : ∀ x ∈ full, linearFormSub B x = X x) (h : B * A = 1)
    (p : MvPolynomial σ ℂ) :
    let P : Matrix (ExponentBox full m K) (ExponentBox full m K) ℂ :=
      properProjection (fun i => blockDegree fullᶜ i.val) J
    let C := boxMatrix full m K (subEnd A)
    let D := boxMatrix full m K (subEnd B)
    let M := boxMatrix full m K (polyMul p)
    let M' := boxMatrix full m K (polyMul (aeval (linearFormSub A) p))
    (P * M' * P - P * C * P * M * P * (D * P)).rank ≤
      Fintype.card {i : ExponentBox full m K //
        blockDegree fullᶜ i.val < J ∧ J ≤ blockDegree fullᶜ i.val + full.card * (m-1)} := by
  intro P C D M M'
  have inv : C * D = 1 := box_inverse full m K A B fa h
  have act : C * M = M' * C := box_conjugate full m K A fa p
  have keep : P * D * P = D * P := box_preserves_projection full m K J B fb
  have eq : P * C * M * P * (D * P) = P * M' * P := by
    rw [Matrix.mul_assoc (P * C * M), ← Matrix.mul_assoc P D P, keep,
      Matrix.mul_assoc P C M, act, ← Matrix.mul_assoc P M' C,
      Matrix.mul_assoc (P * M') C, ← Matrix.mul_assoc C D P, inv, Matrix.one_mul]
  rw [← eq, ← Matrix.sub_mul]
  exact linearSubstitution_trunc_rank A (ExponentBox.inclusion full m K)
    full J m M (D * P) (fun i => i.full_lt)

end Q484.Compression
