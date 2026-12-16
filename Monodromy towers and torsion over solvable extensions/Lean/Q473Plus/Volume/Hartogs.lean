import Q473Plus.Volume.NormalTest
import Q473Plus.Volume.SchemeFrames

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

theorem fraction_regular {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (z : K)
    (localize : ∀ P : Ideal R, P.IsPrime → P.height ≤ 1 →
      ∃ t ∉ P, ∃ y : R, z * algebraMap R K t = algebraMap R K y) :
    ∃ y : R, z = algebraMap R K y := by
  obtain ⟨⟨b, a⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors R) z
  have hne : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  have hab : a.val ∣ b := by
    apply normal_dvd _ _ hne
    intro P hp ht
    obtain ⟨t, hn, y, hy⟩ := localize P hp ht
    refine ⟨t, hn, y, ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, ← ha, ← hy]
    ring
  obtain ⟨y, hy⟩ := hab
  refine ⟨y, ?_⟩
  have hne' : algebraMap R K a.val ≠ 0 := by
    intro he
    exact hne (IsFractionRing.injective R K (he.trans (map_zero _).symm))
  apply mul_right_cancel₀ hne'
  rw [ha, hy, map_mul, mul_comm]

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I : Type} (U : I → X.Opens) [∀ i, Nonempty (U i)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ i, IsNoetherianRing Γ(X, U i)]
    [∀ i, IsIntegrallyClosed Γ(X, U i)]

theorem hartogs_frames (a : I → X.functionFieldˣ)
    (h : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (aff : ∀ i, IsAffineOpen (U i)) (z : X.functionField)
    (reg : ∀ i, ∀ P : Ideal Γ(X, U i), P.IsPrime → P.height ≤ 1 →
      ∃ t ∉ P, ∃ y : Γ(X, U i), z * X.germToFunctionField (U i) t =
        ↑(a i) * X.germToFunctionField (U i) y) :
    z ∈ ⨅ i, LinearMap.range (genericSection X U a i (h i)) := by
  apply (Submodule.mem_iInf _).mpr
  intro i
  letI := functionField_isFractionRing_of_isAffineOpen X (U i) (aff i)
  have hr : ∀ P : Ideal Γ(X, U i), P.IsPrime → P.height ≤ 1 →
      ∃ t ∉ P, ∃ y : Γ(X, U i), z / ↑(a i) * X.germToFunctionField (U i) t =
        X.germToFunctionField (U i) y := by
    intro P hp ht
    obtain ⟨t, hn, y, hy⟩ := reg i P hp ht
    exact ⟨t, hn, y, by rw [div_mul_eq_mul_div, div_eq_iff (a i).ne_zero, hy, mul_comm]⟩
  obtain ⟨y, hy⟩ := fraction_regular (R := Γ(X, U i)) (z / ↑(a i)) hr
  refine ⟨y, ?_⟩
  change (↑(a i) : X.functionField) * algebraMap Γ(X, U i) X.functionField y = z
  exact (mul_comm _ _).trans ((div_eq_iff (a i).ne_zero).mp hy).symm

end Q473Plus.Volume.Cartier
