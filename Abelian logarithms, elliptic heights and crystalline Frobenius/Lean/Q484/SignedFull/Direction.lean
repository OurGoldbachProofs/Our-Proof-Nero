import Q484.SignedFull.Corrected
import Q484.SignedFull.Pair

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix

set_option maxHeartbeats 2100000 in
theorem signed_direction_coordinates {K L E κ ι R : Type*}
    [Field K] [Field L] [CharZero L] [Algebra K L] [CommRing R]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Q : E →ₗ[ℚ] L) (B : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, B x y = B y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q B hs b))
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ι ℚ (⊤ : Submodule ℚ E))
    (hE : (⊤ : Submodule ℚ E) ≠ ⊥)
    (q : ι → L) (H : Sym2 ι → L)
    (hq : ∀ i, q i = Q (d i)) (hH : ∀ i j, H s(i,j) = B (d i) (d j))
    (α β l m : K) (x y : L) (hl : l ≠ 0) (hm : m ≠ 0)
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L m)^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L m)^2)
    (p a : L) (roots : Fin 2 → L) (hp : p ≠ 0) (hd : p + 1 - a ≠ 0)
    (h : ∀ j, roots j ^ 2 - a * roots j + p = 0) (hne : roots 0 ≠ roots 1)
    (V z Z : Fin 2 → PowerSeries L) {den num : PowerSeries L} {δ : L}
    (hh : den ≠ 0)
    (arith : ∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * den = z j * num)
    (recip : ∀ j, z j = C δ * acRootSeries (fun i => (roots i)⁻¹) Z j)
    (φ : R →+* L) (u : Rˣ) (factor : L) (hfactor : factor ≠ 0)
    (low : ∀ k < Fintype.card ι, signedRowCoeff k V = 0)
    (ac : signedRowCoeff (Fintype.card ι) V =
      (φ (u : R) * factor) • ((1 - !![0, -(1 / p); 1, a / p]) ^ 2 *ᵥ ![x, y])) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let corrected := correctedPR p a (algebraMap K L α) (algebraMap K L β) (signedRowCoeff n Z)
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q B d) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q B c i = t * corrected i) ↔ U = ⊤) := by
  obtain ⟨he,hn⟩ := direction_inverse_roots p a roots hp h hne
  have hu (j : Fin 2) : 1 - (roots j)⁻¹ ≠ 0 := by
    intro e
    have hj := he j
    rw [← sub_eq_zero.mp e, one_pow, mul_one, mul_one] at hj
    apply hd
    linear_combination -hj
  obtain ⟨hs',lo,lead⟩ := acRootProjection φ u p a _ V _ x y factor hfactor hp he low ac
  have pair := pair_basis q H Q B d hq hH α β l m x y h0 h1
  obtain ⟨n,hn₀,hn₁,dir⟩ := direction_root_pr Q B hs b hi c d _ z _ hh arith recip
    (Fintype.card ι) lo hE α β (l ^ Fintype.card ι / m^2) _ x y _
    (div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hm)) hs' hn hu pair lead
  refine ⟨n, fun k hk => (acRootSeries_zero_iff _ hn Z k).mp (hn₀ k hk),
    mt (acRootSeries_zero_iff _ hn Z n).mpr hn₁, ?_⟩
  rw [correctedPR_eq p a _ _ roots hp hd h hne Z n] at dir
  exact dir

#print axioms signed_direction_coordinates
end Q484.Signed
