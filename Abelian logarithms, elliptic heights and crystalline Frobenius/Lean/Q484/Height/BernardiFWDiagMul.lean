import Q484.Height.BernardiFWDiag

namespace Q484.Height
open PowerSeries
noncomputable section

private abbrev DiagIndex := Σ _ : ℕ × ℕ, (Σ _ : ℕ × ℕ, ℕ × ℕ)

private def diagIndices (n : ℕ) : Finset DiagIndex :=
  (Finset.HasAntidiagonal.antidiagonal n).sigma fun ij =>
    (Finset.HasAntidiagonal.antidiagonal ij.1).sigma fun _ => Finset.HasAntidiagonal.antidiagonal ij.2

private def diagTranspose (a : DiagIndex) : DiagIndex :=
  ⟨(a.2.1.1+a.2.2.1,a.2.1.2+a.2.2.2), (a.2.1.1,a.2.2.1), (a.2.1.2,a.2.2.2)⟩

private theorem diagTranspose_mem (n : ℕ) (a : DiagIndex) (ha : a ∈ diagIndices n) :
    diagTranspose a ∈ diagIndices n := by
  simp [diagIndices,diagTranspose] at ha ⊢
  omega

private theorem diagTranspose_twice (n : ℕ) (a : DiagIndex) (ha : a ∈ diagIndices n) :
    diagTranspose (diagTranspose a) = a := by
  rcases a with ⟨⟨i,j⟩,⟨u,v⟩,w,z⟩
  simp [diagIndices] at ha
  simp [diagTranspose,ha.2.1,ha.2.2]

variable (F G : PowerSeries (PowerSeries ℂ)) (s : ℂ)

theorem diag_mul : diag (F*G) s = diag F s * diag G s := by
  ext n
  rw [coeff_diag, coeff_mul]
  simp only [coeff_mul, map_sum, coeff_diag]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => diagTranspose a) (fun a _ => diagTranspose a)
    (diagTranspose_mem n) (diagTranspose_mem n) (diagTranspose_twice n)
    (diagTranspose_twice n) ?_
  intro a ha
  change a ∈ diagIndices n at ha
  simp [diagIndices] at ha
  simp only [diagTranspose, ← ha.2.1, pow_add]
  ring

theorem diag_add : diag (F+G) s = diag F s + diag G s := by
  ext n
  simp only [coeff_diag,map_add,mul_add,Finset.sum_add_distrib]

theorem diag_sub : diag (F-G) s = diag F s - diag G s := by
  ext n
  simp only [coeff_diag,map_sub,mul_sub,Finset.sum_sub_distrib]

def diagHom : PowerSeries (PowerSeries ℂ) →+* PowerSeries ℂ where
  toFun F := diag F s
  map_add' F G := diag_add F G s
  map_mul' F G := diag_mul F G s
  map_zero' := by ext n; simp [coeff_diag]
  map_one' := by
    ext n
    rw [coeff_diag, Finset.sum_eq_single_of_mem (0,n) (by simp)]
    · simp
    · rintro ⟨i,j⟩ hij hne
      have hi : i ≠ 0 := by
        intro e
        subst i
        simp at hij
        exact hne (by simp [hij])
      simp [coeff_one, hi]

theorem diagHom_apply (s : ℂ) (F : PowerSeries (PowerSeries ℂ)) :
    diagHom s F = diag F s := rfl

end
end Q484.Height





