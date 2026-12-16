import Q484.SignedFull.DeRham

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix

theorem regulator_direction_full {L E κ ν : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Q : E →ₗ[ℚ] L) (B : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, B x y = B y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q B hs b))
    {U U' : Submodule ℚ E} (c : Basis κ ℚ U) (c' : Basis ν ℚ U')
    (hu : U ≠ ⊥) (hu' : U' ≠ ⊥) :
    basisPR Q B c ≠ 0 ∧ basisPR Q B c' ≠ 0 ∧
    ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q B c i = t * basisPR Q B c' i) ↔ U = U') ∧
    (∀ c₁ : Basis ν ℚ U, ∃ a : ℚ, a ≠ 0 ∧ ∀ i,
      basisPR Q B c i = algebraMap ℚ L (a ^ 2) * basisPR Q B c₁ i) ∧
    ∀ {K ι R W : Type*} [AddCommGroup W] [Field K] [Module L W] [Algebra K L] [CommRing R]
    [Fintype ι] [DecidableEq ι] (d : Basis ι ℚ (⊤ : Submodule ℚ E))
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
    (F : Module.End L W) (ω η reg : W) (e dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1,0]) (hF : e (F ω) = ![0,1])
    (hrel : F (F ω) = (a/p) • F ω - (1/p) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (hchange : F ω = algebraMap K L α • ω + algebraMap K L β • η)
    (hreg : e reg = ![x,y])
    (ac : signedRowCoeff (Fintype.card ι) V =
      e ((φ (u : R) * factor) • (((1-F)^2 : Module.End L W) reg))),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham e p a (signedRowCoeff n Z)
      e (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      let corrected := fun i : Bool => if i then -(dω w 1) else dω w 0
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q B d) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q B c i = t * corrected i) ↔ U = ⊤) := by
  refine ⟨basisPR_ne_zero Q B hs b hi c hu, basisPR_ne_zero Q B hs b hi c' hu',
    basisPR_projective_iff Q B hs b hi c c', fun c₁ => basisPR_same Q B c c₁, ?_⟩
  intro K ι R W _ _ _ _ _ _ _ d
  have hE : (⊤ : Submodule ℚ E) ≠ ⊥ := fun eq => hu (eq_bot_iff.mpr (eq ▸ (le_top : U ≤ ⊤)))
  exact signed_direction_deRham (K := K) (R := R) (W := W) Q B hs b hi c d hE

#print axioms regulator_direction_full
end Q484.Signed
