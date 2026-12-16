import Q484.Signed.SprungIdeal
import Q484.Signed.FieldUnits
import Q484.Signed.Normalization
import Q484.Signed.MarkedElementary
import Q484.Signed.ACInputs
namespace Q484.Signed
open PowerSeries
open scoped Classical

open scoped Matrix TensorProduct

set_option maxHeartbeats 1600000 in
theorem signed_pt_of_ac {K L : Type*} [Field K] [CharZero K] [Field L] {p : ℕ} [Fact p.Prime]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    (Y z roots f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))

    {h g : PowerSeries ℤ_[p]} (e : ℕ)

    (arith : ∀ j, Y j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C (φ ((p : ℤ_[p]) ^ e)) * roots j)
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
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C (φ ((p : ℤ_[p]) ^ e)) * f i)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (aₚ : ℤ) (hp₂ : 2 < p) (hap : (p : ℤ) ∣ aₚ)
    (α β l : K) (m : ℕ) (s x y : L) (ρ : Fin 2 → L)
    (hβ : β ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0)
    (he : ∀ i, algebraMap K L (aₚ : K) * ρ i - algebraMap K L (p : K) * ρ i ^ 2 = 1) (hne : ρ 0 ≠ ρ 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L (aₚ : K))] *
        (!![algebraMap K L (aₚ : K), algebraMap K L (p : K); -1, 0])⁻¹) *ᵥ ![1, -ρ j])
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / (algebraMap K L (m : K)) ^ 2)
    (hn : s ≠ 0)
    (low : ∀ k < Fintype.card ι, signedRowCoeff k Y = 0)
    (lead : ∀ j, coeff (Fintype.card ι) (Y j) = s * ((1 - ρ j) ^ 2 * (x + ρ j * y)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}) :
    (∃ a : Fin 2 → L,
      a 0 = s * (algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) *
        signedRegulator q H (l ^ Fintype.card ι / (m : K) ^ 2) (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K)))) ∧
      a 1 = s * (algebraMap K L (2-(aₚ : K)) *
        signedRegulator q H (l ^ Fintype.card ι / (m : K) ^ 2) (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      ∀ i, (ξ i).order = Fintype.card ι ∧ ∃ u : ℤ_[p]ˣ, coeff (Fintype.card ι) (PowerSeries.map φ (ξ i)) = a i * φ (u : ℤ_[p])) ∧
    (∃ m : ℕ, Fintype.card ι ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hu,hw,hd'⟩ := signedFieldNonzero K hp₂ aₚ hap
  have hr : 0 < Fintype.card ι := Fintype.card_pos
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let t := l ^ Fintype.card ι / (m : K) ^ 2
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hm')
  have normalized (c : K) : x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c := (pair c).trans (signedRegulator_det q H l m c).symm
  obtain ⟨hdet,hd',a,h₀,h₁,leading⟩ :=
    signed_ac_inputs q H A Y (Fintype.card ι) (p : K) (aₚ : K) α β t s x y ρ hp hu hw hd' hβ he hne hA normalized lead
  obtain ⟨orders, analytic⟩ := signed_pt_of_elementary φ hφ Y z roots f A hdet (signed_clearing_ne φ hφ e) arith
    recip decomp ξ rank κ restriction col surj k pt htor lenH lenG lenS coleman q H hi
    hu hw hβ hd' ht s hn hr a h₀ h₁ low leading (fun hi₀ => signed_divisibility_of_ideal φ hφ (ξ 0) (f 0) (sprung hi₀))
  exact ⟨⟨a,h₀,h₁,orders⟩, analytic⟩

end Q484.Signed




