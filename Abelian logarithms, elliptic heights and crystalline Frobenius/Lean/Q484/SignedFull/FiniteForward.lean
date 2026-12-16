import Q484.SignedFull.Units

namespace Q484.Signed
open PowerSeries
open scoped Matrix Classical

noncomputable def bsdScalar {L : Type*} [Field L] (Sha : Type*) (c tors : ℕ)
    (logarithm : L) (r : ℕ) : L :=
  (Nat.card Sha : L) * c / ((tors : L)^2 * logarithm^r)

set_option maxHeartbeats 3400000 in
theorem signed_finite_forward {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {p : ℕ} [Fact p.Prime]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    (V z roots f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))

    {h g : PowerSeries ℤ_[p]} (e : ℕ)

    (ρ : Fin 2 → L)
    (arith : ∀ j, acRootSeries ρ V j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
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
    (α β l : K) (m : ℕ) (x y : L)
    (Sha : Type*) [Nonempty Sha] (c tors : ℕ) (logarithm : L)
    (hc : 0 < c) (htors : 0 < tors) (hlog : logarithm ≠ 0)
    (hβ : β ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0)
    (he : ∀ i, algebraMap K L (aₚ : K) * ρ i - algebraMap K L (p : K) * ρ i ^ 2 = 1) (hne : ρ 0 ≠ ρ 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L (aₚ : K))] *
        (!![algebraMap K L (aₚ : K), algebraMap K L (p : K); -1, 0])⁻¹) *ᵥ ![1, -ρ j])
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L (m : K))^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L (m : K))^2)
    (low : ∀ k < Fintype.card ι, signedRowCoeff k V = 0)
    (ac : Finite Sha → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card ι) V =
      (φ (u : ℤ_[p]) * bsdScalar Sha c tors logarithm (Fintype.card ι)) • ((1 - !![0, -(1 / algebraMap K L (p : K));
        1, algebraMap K L (aₚ : K) / algebraMap K L (p : K)]) ^ 2 *ᵥ ![x, y]))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}) :
    AlgebraicIndependent K (fun j : Bool =>
      if j then signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
        (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))
      else signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
        (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K)))) ∧
    (Finite Sha →
    (∀ i, (ξ i).order = Fintype.card ι) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card ι) (PowerSeries.map φ (ξ 0)) =
      bsdScalar Sha c tors logarithm (Fintype.card ι) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card ι) (PowerSeries.map φ (ξ 1)) =
      bsdScalar Sha c tors logarithm (Fintype.card ι) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card ι ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) /
        (algebraMap K L (2-(aₚ : K)) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    AlgebraicIndependent K f) := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hu, hw, hd⟩ := signedFieldNonzero K hp₂ aₚ hap
  have hdet : ((p : K) - ((aₚ : K) - 1)^2) * ((1-(p : K))/(p : K)) -
      (2-(aₚ : K)) * (2-(aₚ : K)) ≠ 0 := by
    have eq := signedMatrix_det (p : K) (aₚ : K) hp
    simp only [signedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at eq
    rw [eq]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) hp
  have ht : l ^ Fintype.card ι / (m : K)^2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm))
  refine ⟨(signed_regulators_of_marked q H hi (A := α) hu hw hβ hdet ht).1, ?_⟩
  intro hSha
  obtain ⟨u,hu'⟩ := ac hSha
  have hfac : bsdScalar Sha c tors logarithm (Fintype.card ι) ≠ 0 := by
    have hcard : 0 < Nat.card Sha := Nat.card_pos
    unfold bsdScalar
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hcard.ne') (Nat.cast_ne_zero.mpr hc.ne'))
      (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr htors.ne')) (pow_ne_zero _ hlog))
  exact signed_units_forward φ hφ V z roots f A e ρ arith recip decomp ξ rank κ restriction
    col surj k pt htor lenH lenG lenS coleman q H hi aₚ hp₂ hap α β l m x y _ u hfac hβ hl hm
    he hne hA h0 h1 low hu' sprung

#print axioms signed_finite_forward
end Q484.Signed
