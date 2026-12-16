import Q473Plus.Surface.FourHalves

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R]

def standardFour (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 4) R) :=
  (blockGSp R 2).comap (blockGL R 2).toMonoidHom

theorem four_multiplier (g : Matrix.GeneralLinearGroup (Fin 4) R) (μ : R) :
    (∀ x y, standardPair (g.val *ᵥ x) (g.val *ᵥ y) = μ * standardPair x y) ↔
      (blockGL R 2 g).valᵀ * J (Fin 2) R * (blockGL R 2 g).val = μ • J (Fin 2) R := by
  let u := (blockGL R 2 g).val
  have eq (x : Fin 4 → R) : blockVector R 2 (g.val *ᵥ x) = u *ᵥ blockVector R 2 x :=
    blockMatrix_mulVec (n := 2) g.val x
  have via (x y : Fin 4 → R) :
      standardPair (g.val *ᵥ x) (g.val *ᵥ y) = μ * standardPair x y ↔
      (uᵀ * J (Fin 2) R * u).toBilin' (blockVector R 2 x) (blockVector R 2 y) =
        (μ • J (Fin 2) R).toBilin' (blockVector R 2 x) (blockVector R 2 y) := by
    rw [← neg_inj,← mul_neg,← fourHalves_block,← fourHalves_block,← Matrix.toBilin'_comp,
      map_smul]
    change (J (Fin 2) R).toBilin' (blockVector R 2 (g.val *ᵥ x)) (blockVector R 2 (g.val *ᵥ y)) = _ ↔ _
    rw [eq,eq]
    rfl
  constructor
  · intro h
    apply Matrix.toBilin'.injective
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := (blockVector R 2).surjective v
    obtain ⟨y,rfl⟩ := (blockVector R 2).surjective w
    exact (via x y).mp (h x y)
  · intro h x y
    apply (via x y).mpr
    change uᵀ * J (Fin 2) R * u = _ at h
    rw [h]

theorem standardFour_mem (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ standardFour R ↔ ∃ μ : R, ∀ x y,
      standardPair (g.val *ᵥ x) (g.val *ᵥ y) = μ * standardPair x y := by
  constructor
  · rintro ⟨μ,hμ⟩
    exact ⟨μ.val,(four_multiplier g _).mpr hμ⟩
  · rintro ⟨μ,hμ⟩
    let a : Fin 4 → R := ![1,0,0,0]
    let b : Fin 4 → R := ![0,0,1,0]
    have h := hμ ((g⁻¹).val *ᵥ a) ((g⁻¹).val *ᵥ b)
    rw [mulVec_mulVec,mulVec_mulVec,Units.mul_inv,one_mulVec,one_mulVec,
      show standardPair a b = 1 by simp [standardPair,a,b]] at h
    exact ⟨⟨μ,_,h.symm,(mul_comm _ _).trans h.symm⟩,(four_multiplier g μ).mp hμ⟩

theorem standardFour_dual (p : ℕ) [Fact p.Prime] : standardDualGroup (standardFour ℤ_[p]) := by
  intro g
  refine Iff.trans ?_ (standardFour_mem (matrixInverseTranspose _ ℤ_[p] g))
  change blockGL ℤ_[p] 2 g ∈ blockGSp ℤ_[p] 2 ↔
    blockGL ℤ_[p] 2 (matrixInverseTranspose _ ℤ_[p] g) ∈ blockGSp ℤ_[p] 2
  exact (matrixInverseTranspose_mem_blockGSp (blockGL ℤ_[p] 2 g)).symm

end Q473Plus.Surface
