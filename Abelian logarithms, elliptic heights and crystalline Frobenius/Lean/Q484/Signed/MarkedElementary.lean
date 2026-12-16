import Q484.Signed.MarkedLength
import Q484.Signed.ElementaryCharacteristic
namespace Q484.Signed
open PowerSeries
open scoped Classical

open scoped Matrix TensorProduct

set_option maxHeartbeats 1600000 in
theorem signed_pt_of_elementary {K L : Type*} [Field K] [Field L] {p : ℕ} [Fact p.Prime]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    (Y z roots f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    {h g : PowerSeries ℤ_[p]} {d : L}
    (hd : d ≠ 0)
    (arith : ∀ j, Y j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    {M N : Type*} {S : Fin 2 → Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    [∀ i, AddCommGroup (S i)] [∀ i, Module (PowerSeries ℤ_[p]) (S i)]


    (ξ : Fin 2 → PowerSeries ℤ_[p])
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
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g)
    (lenS : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (S i) → HasElementaryCharacteristic (S i) (ξ i))
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C d * f i)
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
    (∀ i, (ξ i).order = r ∧ ∃ u : ℤ_[p]ˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : ℤ_[p])) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  have mapped_ne {x : PowerSeries ℤ_[p]} (hx : x ≠ 0) : PowerSeries.map φ x ≠ 0 := by
    intro hz
    apply hx
    apply PowerSeries.ext
    intro n
    apply hφ
    simpa using congrArg (coeff n) hz
  have hh := mapped_ne lenH.toLocal.1
  have hg := mapped_ne lenG.toLocal.1
  have compare := (reciprocity_scale_iff φ z roots f
    (fun i => col i (restriction κ)) A hA d recip decomp).mp coleman
  exact signed_pt_of_lengths φ hφ Y z roots f A hA hh hg hd arith recip decomp ξ
    rank κ restriction col surj k pt htor lenH.toLocal lenG.toLocal (fun i ht' => (lenS i ht').toLocal)
    compare q H hi hu hw hβ hdet ht s hn hr a h₀ h₁ low leading sprung

end Q484.Signed


