import Q484.Signed.DirectionACRatio
import Q484.SignedFull.Pair
import Q484.SignedFull.Projection

namespace Q484.Signed
open PowerSeries
open scoped Matrix Classical

private theorem absorb_signed_units {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    (φ : ℤ_[p] →+* L) (u v : ℤ_[p]ˣ) (factor regulator : L)
    {c : ℤ_[p]} (hc : IsUnit c) :
    ∃ w : ℤ_[p]ˣ, φ (u : ℤ_[p]) * factor * (φ c * regulator) * φ (v : ℤ_[p]) =
      factor * regulator * φ (w : ℤ_[p]) := by
  obtain ⟨w, rfl⟩ := hc
  refine ⟨u * w * v, ?_⟩
  simp only [Units.val_mul, map_mul]
  ring

set_option maxHeartbeats 2400000 in
theorem signed_units_forward {K L : Type*} [Field K] [CharZero K] [Field L] {p : ℕ} [Fact p.Prime]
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
    (α β l : K) (m : ℕ) (x y factor : L) (u : ℤ_[p]ˣ) (hfactor : factor ≠ 0)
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
    (ac : signedRowCoeff (Fintype.card ι) V =
      (φ (u : ℤ_[p]) * factor) • ((1 - !![0, -(1 / algebraMap K L (p : K));
        1, algebraMap K L (aₚ : K) / algebraMap K L (p : K)]) ^ 2 *ᵥ ![x, y]))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}) :
    (∀ i, (ξ i).order = Fintype.card ι) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card ι) (PowerSeries.map φ (ξ 0)) =
      factor * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card ι) (PowerSeries.map φ (ξ 1)) =
      factor * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card ι ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) /
        (algebraMap K L (2-(aₚ : K)) * signedRegulator q H (l ^ Fintype.card ι / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    AlgebraicIndependent K f := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hn, low', lead⟩ := acRootProjection φ u _ _ ρ V _ x y factor hfactor
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hp) he low ac
  obtain ⟨⟨a, ha, hb, orders⟩, ⟨n, bound, ord, tr⟩, independent⟩ :=
    signed_pt_of_ac φ hφ (acRootSeries ρ V) z roots f A e arith recip decomp ξ
      rank κ restriction col surj k pt htor lenH lenG lenS coleman q H hi
      aₚ hp₂ hap α β l m _ x y ρ hβ hl hm he hne hA
      (pair_det q H α β l (m : K) x y h0 h1) hn low' lead sprung
  obtain ⟨hu, hw, _⟩ := signedUnits hp₂ aₚ hap
  refine ⟨fun i => (orders i).1, ?_, ?_, ⟨n, bound, ord, ?_, tr⟩, independent⟩
  · obtain ⟨v, hv⟩ := (orders 0).2
    have eq : algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) =
        φ ((p : ℤ_[p]) - ((aₚ : ℤ_[p]) - 1)^2) := by simp
    rw [hv, ha, eq]
    exact absorb_signed_units φ u v factor _ hu
  · obtain ⟨v, hv⟩ := (orders 1).2
    have eq : algebraMap K L (2-(aₚ : K)) = φ ((2 : ℤ_[p]) - aₚ) := by
      simp only [map_sub, map_ofNat, map_intCast]
    rw [hv, hb, eq]
    exact absorb_signed_units φ u v factor _ hw
  · have mapped_ne {b : PowerSeries ℤ_[p]} (hb' : b ≠ 0) : PowerSeries.map φ b ≠ 0 := by
      intro hz
      apply hb'
      apply PowerSeries.ext
      intro j
      apply hφ
      simpa using congrArg (coeff j) hz
    obtain ⟨hu', hw', hd⟩ := signedFieldNonzero K hp₂ aₚ hap
    have ht : l ^ Fintype.card ι / (m : K)^2 ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm))
    obtain ⟨r, hr, _, eq, _⟩ := direction_ac_ratio q H hi (acRootSeries ρ V) z roots f A
      (mapped_ne lenH.toLocal.1) (mapped_ne lenG.toLocal.1) (signed_clearing_ne φ hφ e)
      arith recip decomp (p : K) (aₚ : K) α β _ _ x y ρ hp hu' hw' hd hβ ht hn he hne hA
      (pair_ac q H α β l (m : K) x y h0 h1) low' lead
    have en : r = n := by exact_mod_cast hr.symm.trans (ord 0)
    rwa [en] at eq

end Q484.Signed
