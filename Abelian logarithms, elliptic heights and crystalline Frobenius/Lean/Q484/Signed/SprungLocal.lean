import Q484.Signed.IntegralPT
import Q484.Signed.LocalColeman
import Q484.Signed.ReciprocityScale

namespace Q484.Signed
open PowerSeries
open scoped Matrix

theorem sprung_transport {Λ M D S N : Type*} [CommRing Λ]
    [AddCommGroup M] [Module Λ M] [AddCommGroup D] [Module Λ D]
    [AddCommGroup S] [Module Λ S] [AddCommGroup N] [Module Λ N]
    (res : M →ₗ[Λ] D) (col : D →ₗ[Λ] Λ) (surj : Function.Surjective col)
    (j : (D ⧸ LinearMap.ker col) →ₗ[Λ] S) (k : S →ₗ[Λ] N)
    (hj : Function.Exact ((LinearMap.ker col).mkQ.comp res) j)
    (hk : Function.Exact j k) :
    ∃ J : Λ →ₗ[Λ] S, Function.Exact (col.comp res) J ∧ Function.Exact J k := by
  obtain ⟨e, he⟩ := localColemanQuotient col surj res
  refine ⟨j.comp e.symm.toLinearMap, ?_, ?_⟩
  · intro x
    change j (e.symm x) = 0 ↔ _
    rw [hj, ← he]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (congrArg e ha).trans (e.apply_symm_apply x)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (e.symm_apply_apply _).symm⟩
  · intro x
    rw [hk]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, congrArg j (e.symm_apply_apply a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, rfl⟩

/- §8.1, odd good supersingular p, trivial tame component. Sprung
   7.3, 7.6 give surj. Use the same Kato class, differential and period
   in 6.2, 6.4, 6.12 (compare is the signed equality in root coordinates).
   Invoke 7.14 proof (3) and 7.19 only after nonvanishing for each sign.
   7.16 gives sprung, with the nonzero scalar retaining the p-power. -/
theorem sprung_local_signed {K L R : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing R] [IsDomain R] (φ : R →+* L) (hφ : Function.Injective φ)
    (Y z roots f : Fin 2 → PowerSeries L) (ξ : Fin 2 → PowerSeries R)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    {h g : PowerSeries R} {d : L} (hh : PowerSeries.map φ h ≠ 0)
    (hg : PowerSeries.map φ g ≠ 0) (hd : d ≠ 0)
    (arith : ∀ j, Y j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    {M N : Type*} {S : Fin 2 → Type*}
    [AddCommGroup M] [Module (PowerSeries R) M] [Module.IsTorsionFree (PowerSeries R) M]
    [AddCommGroup N] [Module (PowerSeries R) N]
    [∀ i, AddCommGroup (S i)] [∀ i, Module (PowerSeries R) (S i)]
    (rank : Module.rank (PowerSeries R) M = 1) (κ : M)
    {D : Type*} [AddCommGroup D] [Module (PowerSeries R) D]
    (restriction : M →ₗ[PowerSeries R] D)
    (col : Fin 2 → D →ₗ[PowerSeries R] PowerSeries R)
    (surj : ∀ i, Function.Surjective (col i))
    (k : ∀ i, S i →ₗ[PowerSeries R] N)
    (pt : ∀ i, f i ≠ 0 → ∃ j : (D ⧸ LinearMap.ker (col i)) →ₗ[PowerSeries R] S i,
      Function.Exact ((LinearMap.ker (col i)).mkQ.comp restriction) j ∧
      Function.Exact j (k i) ∧ Function.Surjective (k i))
    (htor : Module.IsTorsion (PowerSeries R) N)
    (χ : ∀ i, Submodule (PowerSeries R) (S i) → PowerSeries R)
    (left : ∀ i (W : Submodule (PowerSeries R) (S i))
        (u : (M ⧸ (PowerSeries R) ∙ κ) →ₗ[PowerSeries R]
          (PowerSeries R ⧸ (PowerSeries R) ∙ col i (restriction κ)))
        (v : (PowerSeries R ⧸ (PowerSeries R) ∙ col i (restriction κ)) →ₗ[PowerSeries R] W),
        Function.Injective u → Function.Exact u v → Function.Surjective v →
        Associated (col i (restriction κ)) (h * χ i W))
    (right : ∀ i, Module.IsTorsion (PowerSeries R) (S i) →
        ∀ W : Submodule (PowerSeries R) (S i), Function.Injective W.subtype →
        Function.Exact W.subtype (k i) → Function.Surjective (k i) → Associated (ξ i) (χ i W * g))
    (compare : z = (fun i => PowerSeries.map φ (col i (restriction κ))) ᵥ* A)
    (a : Fin 2 → L) {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k Y = 0)
    (leading : signedRowCoeff r Y = a ᵥ* A.map constantCoeff)
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ (ξ 0) ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Rˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : R)) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  have coleman := (reciprocity_scale_iff φ z roots f
    (fun i => col i (restriction κ)) A hA d recip decomp).mpr compare
  have hn (i : Fin 2) : f i ≠ 0 := by
    obtain ⟨v, hv, cross⟩ := signed_regular_decomposition hh hA
      (signed_root_reciprocity arith recip decomp)
    have hu : IsUnit (A.map constantCoeff) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
    rw [hv] at low leading
    have he : coeff r (v i) = a i :=
      congrFun ((signed_vector_comparison v A hu r a).mpr ⟨low,leading⟩).2 i
    intro hz
    have hvi : v i ≠ 0 := by
      intro hzero
      exact ha i (by rw [← he, hzero, map_zero])
    exact mul_ne_zero hvi hh (by rw [cross i, hz, zero_mul])
  have rows (i : Fin 2) : ∃ J : PowerSeries R →ₗ[PowerSeries R] S i,
      Function.Exact ((col i).comp restriction) J ∧ Function.Exact J (k i) ∧
      Function.Surjective (k i) := by
    obtain ⟨j,hj,hk,hs⟩ := pt i (hn i)
    obtain ⟨J,hJ,hK⟩ := sprung_transport restriction (col i) (surj i) j (k i) hj hk
    exact ⟨J,hJ,hK,hs⟩
  choose J hJ hK hs using rows
  exact integral_signed_poitou_tate φ hφ Y z roots f ξ A hA hh hg hd arith recip decomp
    rank κ (fun i => (col i).comp restriction) J k hJ hK hs htor χ left right
    coleman a hr ha ht low leading sprung

end Q484.Signed
