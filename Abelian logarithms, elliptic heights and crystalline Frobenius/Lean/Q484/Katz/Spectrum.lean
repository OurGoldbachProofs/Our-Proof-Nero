import Q484.Katz.Family
import Q484.Katz.Roots
import Q484.Katz.Descent

namespace Q484.Katz.ShortFamily
open Q484.Crystal

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [CharZero K] [IsAlgClosed K] [IsAlgClosed F]

theorem spectrum (D : ShortFamily F K) (tr : D.transport)
    {x y : K} (ha : D.admissible x y) :
    algebraMap F K (D.liftFrob x y).trace = (D.frob x y).trace ∧
    algebraMap F K (D.liftFrob x y).det = (D.frob x y).det ∧
    (D.frob x y).trace ^ 2 ≠ 4 * (D.frob x y).det := by
  obtain ⟨hB,eq,sep⟩ := tr _ _ ha
  have hu : IsUnit (D.comparison x y).det := by rw [hB]; exact isUnit_one
  have ht : (D.frob x y).trace = ((D.liftFrob x y).map (algebraMap F K)).trace := by
    rw [eq, Matrix.trace_mul_comm _ (D.comparison x y), ← mul_assoc,
      Matrix.mul_nonsing_inv _ hu, one_mul]
  have hd : (D.frob x y).det = ((D.liftFrob x y).map (algebraMap F K)).det := by
    simp [eq, Matrix.det_mul, Matrix.det_nonsing_inv, hB]
  rw [ht,hd]
  exact ⟨by simp [Matrix.trace, Fin.sum_univ_two], by simp [Matrix.det_fin_two], sep⟩

theorem values (D : ShortFamily F K) (tr : D.transport) (sample : D.sampling)
    {x y : K} (ha : D.admissible x y)
    (hv : D.generator x y ≠ 0) {u : K}
    (hu : (D.frob x y).mulVec (D.generator x y) = u • D.generator x y) :
    Transcendental ℚ (unitValue (D.generator x y)) ∧
    ∃ (a : Fin 2 → F) (c : Fin 2 → K), algebraMap F K (a 0) = u ∧ a 0 ≠ a 1 ∧
      12 * c 0 = unitValue (D.generator x y) ∧ AlgebraicIndependent F c ∧
      ∀ i, KatzEigen (D.frob x y) (algebraMap F K (a i)) (c i) := by
  have gen := D.orbit tr sample ha
  obtain ⟨ht,hd,sep⟩ := D.spectrum tr ha
  obtain ⟨_,⟨h₀,h₁⟩,_⟩ := katz_normalize gen hv hu
  have root : u ^ 2 - (D.frob x y).trace * u + (D.frob x y).det = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination -(D.frob x y) 1 0 * h₀ + ((D.frob x y) 0 0 - u) * h₁
  obtain ⟨a,he⟩ := descend_root (D.liftFrob x y).trace (D.liftFrob x y).det u
    (by rw [ht,hd]; exact root)
  obtain ⟨b,hb,hne,roots⟩ := katz_roots a _ _ ht hd (by rw [he]; exact root) sep
  obtain ⟨_,trans,c,hc,ind,eig⟩ := unit_pair gen b hne roots hv (by rw [hb,he]; exact hu)
  exact ⟨trans,b,c,by rw [hb,he],hne,by rw [hc]; rfl,ind,eig⟩

end Q484.Katz.ShortFamily
