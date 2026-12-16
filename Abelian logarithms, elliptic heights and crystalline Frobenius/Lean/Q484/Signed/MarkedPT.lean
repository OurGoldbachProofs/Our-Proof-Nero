import Q484.Signed.SprungLocal
import Q484.Signed.Integration
namespace Q484.Signed
open PowerSeries
open scoped Matrix

theorem integral_pt_of_marked {K L R : Type*} [Field K] [Field L]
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
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    {α β u v w y t : K} (hu : u ≠ 0) (hw : w ≠ 0) (hβ : β ≠ 0)
    (hdet : u * y - v * w ≠ 0) (ht : t ≠ 0)
    (s : L) (hn : s ≠ 0) {r : ℕ} (hr : 0 < r)
    (a : Fin 2 → L)
    (h₀ : a 0 = s * (algebraMap K L u * signedRegulator q H t (signedSlope α β u v)))
    (h₁ : a 1 = s * (algebraMap K L w * signedRegulator q H t (signedSlope α β w y)))
    (low : ∀ k < r, signedRowCoeff k Y = 0)
    (leading : signedRowCoeff r Y = a ᵥ* A.map constantCoeff)
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ (ξ 0) ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Rˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : R)) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  have hratio : Transcendental K (a 0 / a 1) := by
    rw [h₀, h₁, mul_div_mul_left _ _ hn]
    exact (signed_regulators_of_marked (A := α) q H hi hu hw hβ hdet ht).2
  have hne : a 0 / a 1 ≠ 0 := by
    intro he
    apply hratio
    rw [he]
    exact isAlgebraic_zero
  have ha (i : Fin 2) : a i ≠ 0 := by
    fin_cases i
    · change a 0 ≠ 0
      exact fun hz => hne (by rw [hz, zero_div])
    · change a 1 ≠ 0
      exact fun hz => hne (by rw [hz, div_zero])
  exact sprung_local_signed φ hφ Y z roots f ξ A hA hh hg hd arith recip decomp
    rank κ restriction col surj k pt htor χ left right compare a hr ha hratio low leading sprung

end Q484.Signed
