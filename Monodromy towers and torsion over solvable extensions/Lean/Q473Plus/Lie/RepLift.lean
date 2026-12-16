import Q473Plus.Lie.RepSpec
import Q473Plus.Lie.VectorLift
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix
variable {r d p : ℕ} [Fact p.Prime]

theorem rep_lift (mb : SectionTheorem) (rank : r ≤ d^2) (x : RepVar r d → ℤ_[p])
    (rep : ∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
        repLin (matrices x) u * repLin (matrices x) v -
        repLin (matrices x) v * repLin (matrices x) u)
    {n : ℕ} (hn : 0 < n)
    (deep : ∀ j, ∀ y ∈ layer (op (evRep x) repB) ⊤ (d^2),
        (p : ℤ_[p])^(repBound mb d * n) ∣ (repLin (matrices x) y *ᵥ vectorAt x) j) :
    ∃ z : RepVar r d → ℤ_[p],
      (∀ i, ∃ Z : Mat d p, matrices z i - matrices x i = (p : ℤ_[p])^n • Z) ∧
      (∀ i, (p : ℤ_[p])^n ∣ vectorAt x i - vectorAt z i) ∧
      (∀ u v, repLin (matrices z) (op (evRep z) repB u v) =
        repLin (matrices z) u * repLin (matrices z) v -
        repLin (matrices z) v * repLin (matrices z) u) ∧
      ∀ y ∈ layer (op (evRep z) repB) ⊤ (d^2), repLin (matrices z) y *ᵥ vectorAt z = 0 := by
  let F := repSystem r d (d^2)
  have sol : ∀ P ∈ F, (p : ℤ_[p])^(precision mb F*n) ∣ valueAt x P := by
    apply (repSystem_iff x (d^2) (fun a => (p : ℤ_[p])^(precision mb F*n) ∣ a)).mpr
    constructor
    · intro i j a b
      rw [(rep_relation x).mpr rep i j a b]
      exact dvd_zero _
    · intro w hw a
      exact (pow_dvd_pow _ (Nat.mul_le_mul_right n (repBound_le mb rank))).trans
        (deep a _ (word_mem (evRep x) repB (d^2) w hw))
  obtain ⟨z,hz,eq⟩ := effective_lift mb F hn x sol
  refine ⟨z,?_,?_,rep_zero z (d^2) eq⟩
  · intro i
    exact mat_sub_eq_pow_smul (fun a b => hz (.inr (.inl (i,a,b))))
  · intro i
    exact dvd_sub_comm.mp (hz (.inr (.inr i)))
end Q473Plus.Lie.Grid.Model
