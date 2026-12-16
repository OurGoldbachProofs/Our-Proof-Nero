import Q484.Smooth.GlobalShiftProduct
import Q484.Smooth.Ideal

namespace Q484.Smooth
open Q484.Compression Q484.Corners
noncomputable section

variable (A : Type) [DecidableEq A] {R G : Type} [Fintype R]
    {K : Type*} [Field K] {d J : ℕ}
    (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)

def globalShiftJointField :
    Matrix ((A × (R → G)) × (R → JetIndex d J)) ((A × (R → G)) × (R → JetIndex d J)) K :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then
    ∏ r, U r (i.2 r, i.1.2 r) (j.2 r, j.1.2 r) else 0

theorem globalShiftJointField_apply (i j : (A × (R → G)) × (R → JetIndex d J)) :
    globalShiftJointField A U i j = if i.1.1 = j.1.1 then
      ∏ r, U r (i.2 r, i.1.2 r) (j.2 r, j.1.2 r) else 0 := rfl

theorem globalShiftJointField_map [DecidableEq R] [Fintype G] [DecidableEq G]
    (τ : K →+* ℂ) :
    (globalShiftJointField A U).map τ = globalShiftJoint A (fun r => (U r).map τ) := by
  ext i j
  simp only [Matrix.map_apply, globalShiftJointField_apply, globalShiftJoint,
    Matrix.submatrix_apply, Matrix.kronecker_apply, multiJointRows, Equiv.coe_fn_mk,
    Matrix.one_apply, jointMatrix, piMatrix_apply]
  by_cases h : i.1.1 = j.1.1 <;> simp [h, map_prod]

theorem globalShiftJointField_clears {S : Type*} [CommRing S] [Algebra S K]
    (D : R → Ideal S) (h : ∀ r i j, IdealClears (D r) (U r i j))
    (i j : (A × (R → G)) × (R → JetIndex d J)) :
    IdealClears (∏ r, D r) (globalShiftJointField A U i j) := by
  classical
  rw [globalShiftJointField_apply]
  split
  · suffices ∀ s : Finset R, IdealClears (∏ r ∈ s, D r)
        (∏ r ∈ s, U r (i.2 r, i.1.2 r) (j.2 r, j.1.2 r)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      exact fun a _ => ⟨a, mul_one _⟩
    | @insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr]
      exact (h r _ _).mul ih
  · exact fun a _ => ⟨0, by simp⟩

theorem globalShiftJointField_bound (τ : K →+* ℂ) (B : R → ℝ)
    (hB : ∀ r, 0 ≤ B r) (h : ∀ r i j, ‖τ (U r i j)‖ ≤ B r)
    (i j : (A × (R → G)) × (R → JetIndex d J)) :
    ‖τ (globalShiftJointField A U i j)‖ ≤ ∏ r, B r := by
  rw [globalShiftJointField_apply]
  split
  · rw [map_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => h r _ _)
  · rw [map_zero, norm_zero]
    exact Finset.prod_nonneg fun r _ => hB r

end
end Q484.Smooth
