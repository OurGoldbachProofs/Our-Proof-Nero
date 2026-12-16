import Q484.Signed.PoitouTate
import Q484.Signed.IntegralReciprocity

namespace Q484.Signed
open PowerSeries
open scoped Matrix

theorem integral_signed_poitou_tate {K L R : Type*} [Field K] [Field L]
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
    (loc : Fin 2 → M →ₗ[PowerSeries R] PowerSeries R)
    (j : ∀ i, PowerSeries R →ₗ[PowerSeries R] S i)
    (k : ∀ i, S i →ₗ[PowerSeries R] N)
    (hj : ∀ i, Function.Exact (loc i) (j i)) (hk : ∀ i, Function.Exact (j i) (k i))
    (hs : ∀ i, Function.Surjective (k i)) (htor : Module.IsTorsion (PowerSeries R) N)
    (χ : ∀ i, Submodule (PowerSeries R) (S i) → PowerSeries R)
    (left : ∀ i (W : Submodule (PowerSeries R) (S i))
        (u : (M ⧸ (PowerSeries R) ∙ κ) →ₗ[PowerSeries R]
          (PowerSeries R ⧸ (PowerSeries R) ∙ loc i κ))
        (v : (PowerSeries R ⧸ (PowerSeries R) ∙ loc i κ) →ₗ[PowerSeries R] W),
        Function.Injective u → Function.Exact u v → Function.Surjective v →
        Associated (loc i κ) (h * χ i W))
    (right : ∀ i, Module.IsTorsion (PowerSeries R) (S i) →
        ∀ W : Submodule (PowerSeries R) (S i), Function.Injective W.subtype →
        Function.Exact W.subtype (k i) → Function.Surjective (k i) → Associated (ξ i) (χ i W * g))
    (coleman : ∀ i, PowerSeries.map φ (loc i κ) = C d * f i)
    (a : Fin 2 → L) {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k Y = 0)
    (leading : signedRowCoeff r Y = a ᵥ* A.map constantCoeff)
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ (ξ 0) ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Rˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : R)) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  refine integral_signed_reciprocity φ hφ Y z roots f (fun i => loc i κ) ξ A hA
    hh hg hd arith recip decomp coleman a hr ha ht low leading ?_ sprung
  intro i hi
  have hn : loc i κ ≠ 0 := by
    intro e
    have hc : (C d : PowerSeries L) ≠ 0 := by
      intro eq
      exact hd (by simpa using congrArg (constantCoeff (R := L)) eq)
    exact mul_ne_zero hc hi (by rw [← coleman, e, map_zero])
  exact (poitou_tate_characteristic rank (loc i) (j i) (k i) (hj i) (hk i)
    (hs i) htor κ hn (χ i) h (ξ i) g (left i) (right i)).2.2

end Q484.Signed
