import Q484.Projection.ProjectiveChartRing

open MvPolynomial Q484.Projection.ProjectiveChart

namespace Q484.Projection.Veronese
noncomputable section
open scoped Classical

abbrev Coord (ι : Type) := Option (ι × ι)

variable {ι F : Type} [Field F] (p : MvPolynomial ι F) (d : ℕ)

def forms : Coord ι → MvPolynomial ι F
  | none => p
  | some (i,j) => X i ^ d * X j

def diag (i : ι) : Coord ι := some (i,i)

theorem forms_homogeneous (hp : p.IsHomogeneous (d + 1)) (k : Coord ι) :
    (forms p d k).IsHomogeneous (d + 1) := by
  rcases k with _ | ⟨i,j⟩
  · exact hp
  · exact (isHomogeneous_X_pow (R := F) i d).mul (isHomogeneous_X F j)

variable (i : ι)

theorem forms_diag : forms p d (diag i) = X i ^ (d + 1) := by
  rw [pow_succ]
  rfl

theorem specialize_diag : specialize F i (forms p d (diag i)) = 1 := by
  rw [forms_diag, map_pow, specialize_self, one_pow]

def chartMap : poly F (diag i) →ₐ[F] poly F i :=
  aeval (fun k : {k : Coord ι // k ≠ diag i} => specialize F i (forms p d k.val))

theorem chartMap_specialize_X (k : Coord ι) :
    chartMap p d i (specialize F (diag i) (X k)) = specialize F i (forms p d k) := by
  by_cases h : k = diag i
  · subst k
    rw [specialize_self, map_one, specialize_diag]
  · rw [specialize, eval₂Hom_X', dite_eq_right h, chartMap, aeval_X]

theorem chartMap_surjective : Function.Surjective (chartMap p d i) := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a, (chartMap p d i).commutes a⟩
  | add q r hq hr =>
    obtain ⟨u, rfl⟩ := hq
    obtain ⟨v, rfl⟩ := hr
    exact ⟨u + v, map_add _ _ _⟩
  | mul_X q j hq =>
    obtain ⟨u, rfl⟩ := hq
    refine ⟨u * specialize F (diag i) (X (some (i,j.val))), ?_⟩
    rw [map_mul, chartMap_specialize_X, forms, map_mul, map_pow, specialize_self,
      one_pow, one_mul, specialize, eval₂Hom_X', dite_eq_right j.property]

end
end Q484.Projection.Veronese
