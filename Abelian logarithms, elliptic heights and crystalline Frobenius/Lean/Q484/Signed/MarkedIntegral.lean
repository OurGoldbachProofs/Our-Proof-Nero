import Q484.Signed.MarkedPT
import Q484.Signed.SelmerIntegral
namespace Q484.Signed
open PowerSeries
open scoped Matrix TensorProduct

set_option maxHeartbeats 1600000 in
theorem signed_pt_of_integral {K L : Type*} [Field K] [Field L] {p : ℕ} [Fact p.Prime]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    (Y z roots f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    {h g : PowerSeries ℤ_[p]} {d : L} (hh : PowerSeries.map φ h ≠ 0)
    (hg : PowerSeries.map φ g ≠ 0) (hd : d ≠ 0)
    (arith : ∀ j, Y j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    {M N : Type*} {S : Fin 2 → Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    [∀ i, AddCommGroup (S i)] [∀ i, Module (PowerSeries ℤ_[p]) (S i)]
    [∀ i, Module ℤ_[p] (S i)]

    (data : ∀ i, SignedCharacteristic p (S i))
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    {D : Type*} [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (surj : ∀ i, Function.Surjective (col i))
    (k : ∀ i, S i →ₗ[PowerSeries ℤ_[p]] N)
    (pt : ∀ i, f i ≠ 0 → ∃ j : (D ⧸ LinearMap.ker (col i)) →ₗ[PowerSeries ℤ_[p]] S i,
      Function.Exact ((LinearMap.ker (col i)).mkQ.comp restriction) j ∧
      Function.Exact j (k i) ∧ Function.Surjective (k i))
    (htor : Module.IsTorsion (PowerSeries ℤ_[p]) N)
    (χ : ∀ i, Submodule (PowerSeries ℤ_[p]) (S i) → PowerSeries ℤ_[p])
    (left : ∀ i (W : Submodule (PowerSeries ℤ_[p]) (S i))
        (u : (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) →ₗ[PowerSeries ℤ_[p]]
          (PowerSeries ℤ_[p] ⧸ (PowerSeries ℤ_[p]) ∙ col i (restriction κ)))
        (v : (PowerSeries ℤ_[p] ⧸ (PowerSeries ℤ_[p]) ∙ col i (restriction κ)) →ₗ[PowerSeries ℤ_[p]] W),
        Function.Injective u → Function.Exact u v → Function.Surjective v →
        Associated (col i (restriction κ)) (h * χ i W))
    (right : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (S i) →
        ∀ W : Submodule (PowerSeries ℤ_[p]) (S i), Function.Injective W.subtype →
        Function.Exact W.subtype (k i) → Function.Surjective (k i) → Associated (data i).ξ (χ i W * g))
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
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ (data 0).ξ ∣ C c * f 0) :
    (∀ i, (data i).ξ.order = r ∧ ∃ u : ℤ_[p]ˣ, coeff r (PowerSeries.map φ (data i).ξ) = a i * φ (u : ℤ_[p])) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  exact integral_pt_of_marked φ hφ Y z roots f (fun i => (data i).ξ) A hA hh hg hd
    arith recip decomp rank κ restriction col surj k pt htor χ left right compare
    q H hi hu hw hβ hdet ht s hn hr a h₀ h₁ low leading sprung

end Q484.Signed
