import Q484.Compression.Regroup

namespace Q484.Compression

/-- Coordinates of the inverse in the two (possibly different) index sets. -/
theorem exists_inverse_of_mulVec_bijective {X Z : Type*}
    [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (U : Matrix Z X ℂ) (h : Function.Bijective U.mulVec) :
    ∃ V : Matrix X Z ℂ, V * U = 1 ∧ U * V = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.toLin' U) h
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.symm_apply_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.apply_symm_apply v

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
variable [Fintype G] [Fintype (AddChar G ℂ)] [Fintype H]
variable [DecidableEq (AddChar G ℂ)] [DecidableEq H]
variable {d m N w : ℕ}

theorem ambientColumns_inverse (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w)
    (z : Fin d × AddChar G ℂ → ℂ)
    (sep : ∀ a b : Fin d × AddChar G ℂ,
      complexAddCharRestriction H a.2 = complexAddCharRestriction H b.2 →
      z a = z b → a = b) :
    ∃ V : Matrix (Fin d × AddChar G ℂ) (H × Fin m) ℂ,
      V * ambientColumns H m z = 1 ∧ ambientColumns H m z * V = 1 :=
  exists_inverse_of_mulVec_bijective _ (ambientColumns_bijective H hsize hm z sep)

end Q484.Compression
