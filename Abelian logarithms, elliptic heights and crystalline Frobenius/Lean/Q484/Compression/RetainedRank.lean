import Q484.Compression.ProjectedRank
import Q484.Compression.BoxRank
import Q484.Compression.BoxLayer

noncomputable section
namespace Q484.Compression
open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ)

def retainedMatrix (T : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) :=
  properRestriction (fun i : ExponentBox full m (J + full.card * (m-1)) =>
    blockDegree fullᶜ i.val) J (boxMatrix full m (J + full.card * (m-1)) T)

theorem retained_inverse (A B : Matrix σ σ ℂ)
    (fa : ∀ x ∈ full, linearFormSub A x = X x)
    (fb : ∀ x ∈ full, linearFormSub B x = X x) (h : B * A = 1) :
    retainedMatrix full m J (subEnd A) * retainedMatrix full m J (subEnd B) = 1 :=
  properRestriction_inverse _ J _ _
    (box_preserves_projection full m _ J B fb) (box_inverse full m _ A B fa h)

theorem retained_conjugation (A B : Matrix σ σ ℂ)
    (fa : ∀ x ∈ full, linearFormSub A x = X x)
    (fb : ∀ x ∈ full, linearFormSub B x = X x)
    (h : B * A = 1) (h' : A * B = 1)
    (p : MvPolynomial σ ℂ) (hd : 0 < (fullᶜ).card) :
    let C := retainedMatrix full m J (subEnd A)
    let D := retainedMatrix full m J (subEnd B)
    let M := retainedMatrix full m J (polyMul p)
    let T := retainedMatrix full m J (polyMul (aeval (linearFormSub A) p))
    C * D = 1 ∧ D * C = 1 ∧ J * (T - C * M * D).rank ≤
      (fullᶜ).card * (full.card * (m-1)) * Fintype.card (RetainedBox full m J) := by
  intro C D M T
  refine ⟨retained_inverse full m J A B fa fb h, retained_inverse full m J B A fb fa h', ?_⟩
  let K := J + full.card * (m-1)
  exact (Nat.mul_le_mul_left J ((projected_rank_le
    (fun i : ExponentBox full m K => blockDegree fullᶜ i.val) J
    (boxMatrix full m K (subEnd A)) (boxMatrix full m K (polyMul p))
    (boxMatrix full m K (subEnd B))
    (boxMatrix full m K (polyMul (aeval (linearFormSub A) p)))).trans
    (box_truncated_conjugation full m K J A B fa fb h p))).trans
    (box_terminal_ratio full m J hd)

end Q484.Compression
