import Q484.Signed.PoitouLength
import Q484.Signed.CyclicLength
import Q484.Signed.LambdaPrime
import Q484.Signed.MarkedPT
import Q484.Signed.SelmerIntegral
namespace Q484.Signed
open PowerSeries
open scoped Classical
attribute [local instance] lambdaNormalization
open scoped Matrix TensorProduct

set_option maxHeartbeats 1600000 in
theorem signed_pt_of_lengths {K L : Type*} [Field K] [Field L] {p : ℕ} [Fact p.Prime]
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
    (lenH : IsLocalCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : IsLocalCharacteristic N g)
    (lenS : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (S i) → IsLocalCharacteristic (S i) (ξ i))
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
    (∀ i, (ξ i).order = r ∧ ∃ u : ℤ_[p]ˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : ℤ_[p])) ∧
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
  have coleman := (reciprocity_scale_iff φ z roots f
    (fun i => col i (restriction κ)) A hA d recip decomp).mpr compare
  refine integral_signed_reciprocity φ hφ Y z roots f (fun i => col i (restriction κ))
    ξ A hA hh hg hd arith recip decomp coleman a hr ha hratio low leading ?_ sprung
  intro i hi'
  obtain ⟨j,hj,hk,hs⟩ := pt i hi'
  obtain ⟨J,hJ,hK⟩ := sprung_transport restriction (col i) (surj i) j (k i) hj hk
  have hnonzero : col i (restriction κ) ≠ 0 := by
    intro e
    have hc : (C d : PowerSeries L) ≠ 0 := by
      intro eq
      exact hd (by simpa using congrArg (constantCoeff (R := L)) eq)
    exact mul_ne_zero hc hi' (by rw [← coleman, e, map_zero])
  refine poitou_tate_length rank ((col i).comp restriction) J (k i) hJ hK hs htor κ hnonzero
    lenH ⟨hnonzero, ?_⟩ (lenS i) lenG
  intro q hq P hP he
  exact cyclic_length hq he hnonzero

end Q484.Signed

