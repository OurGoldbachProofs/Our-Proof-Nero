import Q484.Signed.CMMarkParameterShear

namespace Q484.Signed
open Polynomial

variable {K : Type*} [Field K]

theorem cm_translation_shear_degree (n l x₀ x : K) :
    (cmTranslationShear X (C n) (C l) (C x₀) (C x)).natDegree ≤ 1 := by
  unfold cmTranslationShear
  compute_degree!

theorem cm_central_shear_degree (n g χ q lz lt x₀ xt y : K) :
    (cmCentralShear X (C n) (C g) (C χ) (C q) (C lz) (C lt) (C x₀) (C xt) (C y)).natDegree ≤ 2 := by
  unfold cmCentralShear
  compute_degree!

private theorem cm_shear_val (a : K) (ha : IsIntegral ℤ a) :
    (integralClosure ℤ K).val.toRingHom ⟨a,ha⟩ = a := rfl

private theorem cm_shear_coeff_map (P : Polynomial (integralClosure ℤ K)) (i : ℕ) :
    IsIntegral ℤ ((P.map (integralClosure ℤ K).val.toRingHom).coeff i) := by
  rw [coeff_map]
  exact (P.coeff i).property

theorem cm_translation_shear_integral {n l x₀ x : K}
    (hn : IsIntegral ℤ n) (hl : IsIntegral ℤ l)
    (hx₀ : IsIntegral ℤ x₀) (hx : IsIntegral ℤ x) (i : ℕ) :
    IsIntegral ℤ ((cmTranslationShear X (C n) (C l) (C x₀) (C x)).coeff i) := by
  let P : Polynomial (integralClosure ℤ K) :=
    cmTranslationShear X (C ⟨n,hn⟩) (C ⟨l,hl⟩) (C ⟨x₀,hx₀⟩) (C ⟨x,hx⟩)
  simpa only [P, cmTranslationShear, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, cm_shear_val]
    using cm_shear_coeff_map P i

theorem cm_central_shear_integral {n g χ q lz lt x₀ xt y : K}
    (hn : IsIntegral ℤ n) (hg : IsIntegral ℤ g) (hχ : IsIntegral ℤ χ)
    (hq : IsIntegral ℤ q) (hlz : IsIntegral ℤ lz) (hlt : IsIntegral ℤ lt)
    (hx₀ : IsIntegral ℤ x₀) (hxt : IsIntegral ℤ xt) (hy : IsIntegral ℤ y) (i : ℕ) :
    IsIntegral ℤ ((cmCentralShear X (C n) (C g) (C χ) (C q) (C lz) (C lt)
      (C x₀) (C xt) (C y)).coeff i) := by
  let P : Polynomial (integralClosure ℤ K) :=
    cmCentralShear X (C ⟨n,hn⟩) (C ⟨g,hg⟩) (C ⟨χ,hχ⟩) (C ⟨q,hq⟩)
      (C ⟨lz,hlz⟩) (C ⟨lt,hlt⟩) (C ⟨x₀,hx₀⟩) (C ⟨xt,hxt⟩) (C ⟨y,hy⟩)
  simpa only [P, cmCentralShear, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, cm_shear_val]
    using cm_shear_coeff_map P i

end Q484.Signed

