import Q473Plus.WordBlocks

namespace Q473Plus
open Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

theorem block_error_absorbed (t : ℕ) (hn : 3 ≤ n) (hs : 0 < t % n)
    (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (deep : ∀ z, p • z ∈ L)
    (e : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) (he : e ∈ (coordinateScale p n t).range) :
    p • e ∈ matrixImages (weightSL (p : ℤ_[p]) n t) L := by
  rw [← standardImages_eq p n t hn hs,← matrixImages_top] at he
  let D := matrixImages (weightSL (p : ℤ_[p]) n t) L
  let c : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :=
    p • AddMonoidHom.id _
  have le : matrixImages (weightSL (p : ℤ_[p]) n t) ⊤ ≤ D.comap c := by
    rw [matrixImages,AddSubgroup.closure_le]
    rintro _ ⟨Z,hZ,z,_,rfl⟩
    change p • blockLie Z z ∈ D
    have eq : blockLie Z (p • z) = p • blockLie Z z := by
      apply Prod.ext
      · exact map_nsmul (Matrix.toLin' Z) p z.1
      · change -((Matrix.toLin' Z.transpose) (p • z.2)) = p • -((Matrix.toLin' Z.transpose) z.2)
        rw [map_nsmul,smul_neg]
    rw [← eq]
    exact AddSubgroup.subset_closure ⟨Z,hZ,_,deep z,rfl⟩
  exact le he

theorem plane_contains_p (first last middle : Fin n)
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    p • z ∈ (planeMap first last middle).range.comap (residueReduction p n) := by
  rw [AddSubgroup.mem_comap,map_nsmul]
  have h : p • residueReduction p n z = 0 := by
    apply Prod.ext <;> funext i <;> simp [nsmul_eq_mul]
  rw [h]
  exact AddSubgroup.zero_mem _

end Q473Plus
