import Q484.Corners.Transport

noncomputable section
namespace Q484.Corners
open Q484.Compression

variable {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]

/-- The register controls the label permutation and is left unchanged. -/
def labelPerm (e : I → Equiv.Perm Λ) : Equiv.Perm (Λ × I) where
  toFun p := (e p.2 p.1, p.2)
  invFun p := ((e p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem labelPerm_shift_entry (e : I → Equiv.Perm Λ) (Z : Matrix I I ℂ)
    (h : ∀ i j, Z i j ≠ 0 → e i = e j) (p q : Λ × I) :
    registerShift Λ Z (labelPerm e p) (labelPerm e q) = registerShift Λ Z p q := by
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  change (if e i a = e j b then Z i j else 0) = (if a = b then Z i j else 0)
  by_cases hz : Z i j = 0
  · simp [hz]
  · simp only [h i j hz, (e j).injective.eq_iff]

theorem labelPerm_shift (e : I → Equiv.Perm Λ) (Z : Matrix I I ℂ)
    (h : ∀ i j, Z i j ≠ 0 → e i = e j) :
    finitePull (labelPerm e).symm * registerShift Λ Z * finitePull (labelPerm e) =
      registerShift Λ Z := by
  have ht := finitePull_conjugate (labelPerm e).symm (registerShift Λ Z)
  refine ht.trans ?_
  ext p q
  exact labelPerm_shift_entry (fun i => (e i).symm) Z
    (fun i j hij => congrArg (fun f : Equiv.Perm Λ => f.symm) (h i j hij)) p q

/-- In the retained Taylor box, the permutation is identity on the Taylor coordinate. -/
theorem labelPerm_shift_lift (X : Type*) [Fintype X] [DecidableEq X]
    (e : I → Equiv.Perm Λ) (Z : Matrix I I ℂ) (h : ∀ i j, Z i j ≠ 0 → e i = e j) :
    let π := Equiv.prodCongr (Equiv.refl X) (labelPerm e)
    finitePull π.symm * registerShift X (registerShift Λ Z) * finitePull π =
      registerShift X (registerShift Λ Z) := by
  intro π
  have ht := finitePull_conjugate π.symm (registerShift X (registerShift Λ Z))
  refine ht.trans ?_
  ext ⟨x,p⟩ ⟨y,q⟩
  change (if x = y then registerShift Λ Z ((labelPerm e).symm p) ((labelPerm e).symm q)
    else 0) = (if x = y then registerShift Λ Z p q else 0)
  have he : registerShift Λ Z ((labelPerm e).symm p) ((labelPerm e).symm q) =
      registerShift Λ Z p q :=
    labelPerm_shift_entry (fun i => (e i).symm) Z
      (fun i j hij => congrArg (fun f : Equiv.Perm Λ => f.symm) (h i j hij)) p q
  rw [he]

end Q484.Corners
