import Q484.SignedFull.Claim
import Q484.SignedFull.DeRham
import Q484.Signed.ReciprocityScale

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
universe uD uB uSha uK uL uM uN
theorem signedClaim.comparison (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (B : Fin 2 → Type uB) [∀ i, AddCommGroup (B i)] (σ : ∀ i, B i ≃+ B i)
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (B i))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha] (r : ℕ)
    (claim : signedClaim.{uD,uB,uSha,uK,uL,uM,uN,0} p aₚ D col B σ ξ Sha r) (hp₂ : 2 < p) (hap : (p : ℤ) ∣ aₚ)
    {K : Type uK} {L : Type uL} {E W τ : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] [AddCommGroup W] [Module L W]
    [Fintype τ] [DecidableEq τ]
    (V z Z f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries ℤ_[p]} (e : ℕ)
    (roots : Fin 2 → L)
    (poly : ∀ i, roots i ^ 2 - algebraMap K L (aₚ : K) * roots i + algebraMap K L (p : K) = 0)
    (sep : roots 0 ≠ roots 1)
    (arith : ∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j = f 0 * A 0 j + f 1 * A 1 j)
    {M : Type uM} {N : Type uN}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (surj : ∀ i, Function.Surjective (col i))
    (k : ∀ i, KummerChar (B i) →ₗ[PowerSeries ℤ_[p]] N)
    (pt : ∀ i, f i ≠ 0 → ∃ j : (D ⧸ LinearMap.ker (col i)) →ₗ[PowerSeries ℤ_[p]] KummerChar (B i),
      Function.Exact ((LinearMap.ker (col i)).mkQ.comp restriction) j ∧
      Function.Exact j (k i) ∧ Function.Surjective (k i))
    (htor : Module.IsTorsion (PowerSeries ℤ_[p]) N)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g)
    (compare : z = (fun i => PowerSeries.map φ (col i (restriction κ))) ᵥ* A)
    [Nonempty (Fin (finrank ℚ E))]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hE : (⊤ : Submodule ℚ E) ≠ ⊥)
    {U : Submodule ℚ E} (basis : Basis τ ℚ U)
    (q : (Fin (finrank ℚ E)) → L) (H : Sym2 (Fin (finrank ℚ E)) → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (entries : Sum.elim q H = directionEntries Q T hs b)
    (α β l : K) (m : ℕ) (x y : L)
    (c tors : ℕ) (logarithm : L)
    (hc : 0 < c) (htors : 0 < tors) (hlog : logarithm ≠ 0)
    (hl : l ≠ 0) (hm : m ≠ 0)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L (aₚ : K))] *
        (!![algebraMap K L (aₚ : K), algebraMap K L (p : K); -1, 0])⁻¹) *ᵥ ![1, -(roots j)⁻¹])
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L (m : K))^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L (m : K))^2)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ E)), signedRowCoeff k V = 0)
    (F : Module.End L W) (ω η reg : W) (coord dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (algebraMap K L (aₚ : K)/algebraMap K L (p : K)) • F ω -
      (1/algebraMap K L (p : K)) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (hchange : F ω = algebraMap K L α • ω + algebraMap K L β • η)
    (hreg : coord reg = ![x,y])
    (ac : Finite Sha → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ E))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha c tors logarithm (Fintype.card (Fin (finrank ℚ E)))) •
        (((1-F)^2 : Module.End L W) reg)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}) 
    (hr : Fintype.card (Fin (finrank ℚ E)) = r) :
    (
    (∀ i, (ξ i).order = r ↔ Finite Sha) ∧
    (Finite Sha → ∀ i, (Finite (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).ker ∧
      Finite ((B i ⧸ ((σ i).toAddMonoidHom - AddMonoidHom.id (B i)).range) ⧸
        (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).range)) ∧
      ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
        Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar (B i))
          ≃ₗ[Localization I.primeCompl] (Fin r → Localization I.primeCompl ⧸
            Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X}))) ∧
    AlgebraicIndependent K (fun j : Bool =>
      if j then signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
        (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))
      else signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
        (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K)))) ∧
    (Finite Sha →
    (∀ i, (ξ i).order = Fintype.card (Fin (finrank ℚ E))) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ E))) (PowerSeries.map φ (ξ 0)) =
      bsdScalar Sha c tors logarithm (Fintype.card (Fin (finrank ℚ E))) * signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ E))) (PowerSeries.map φ (ξ 1)) =
      bsdScalar Sha c tors logarithm (Fintype.card (Fin (finrank ℚ E))) * signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card (Fin (finrank ℚ E)) ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) * signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) /
        (algebraMap K L (2-(aₚ : K)) * signedRegulator q H (l ^ Fintype.card (Fin (finrank ℚ E)) / (m : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    AlgebraicIndependent K f)) ∧
    (Finite Sha → ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord (algebraMap K L (p : K)) (algebraMap K L (aₚ : K)) (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      let corrected := fun i : Bool => if i then -(dω w 1) else dω w 0
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q T (b.map (Submodule.topEquiv).symm)) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q T basis i = t * corrected i) ↔ U = ⊤)) := by
  have hp : algebraMap K L (p : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hd : algebraMap K L (p : K) + 1 - algebraMap K L (aₚ : K) ≠ 0 := by
    simpa using (signedFieldNonzero L hp₂ aₚ hap).2.2
  obtain ⟨he,hne⟩ := direction_inverse_roots _ _ roots hp poly sep
  have hβ : β ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mp
    (companionTransverse _ _ F ω η coord hω hF hchange)
  have hdet := signed_sprung_det A _ _ _ hp he hne hA
  have coleman := (reciprocity_scale_iff φ z _ f (fun i => col i (restriction κ)) A
    hdet _ recip decomp).mpr compare
  constructor
  · refine claim φ hφ V z _ f A e _ arith recip decomp rank κ restriction surj k pt htor
      lenH lenG coleman q H hi α β l m x y c tors logarithm hc htors hlog hβ hl hm he hne
      hA h0 h1 low ?_ sprung hr
    intro fin
    obtain ⟨u,hu⟩ := ac fin
    rw [map_smul, companionSquare _ _ F ω coord hω hF hrel, hreg] at hu
    exact ⟨u,hu⟩
  · intro fin
    obtain ⟨u,hu⟩ := ac fin
    have hfac : bsdScalar Sha c tors logarithm (Fintype.card (Fin (finrank ℚ E))) ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr hc.ne'))
        (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr htors.ne')) (pow_ne_zero _ hlog))
    have hh : PowerSeries.map φ h ≠ 0 := by
      intro hz
      apply lenH.toLocal.1
      apply PowerSeries.ext
      intro n
      apply hφ
      simpa using congrArg (coeff n) hz
    have hiQ : AlgebraicIndependent ℚ (directionEntries Q T hs b) := by
      rw [← entries]
      exact hi.restrictScalars (algebraMap ℚ K).injective
    exact signed_direction_deRham Q T hs b hiQ basis (b.map (Submodule.topEquiv).symm) hE
      q H (fun i => congrFun entries (.inl i)) (fun i j => congrFun entries (.inr s(i,j)))
      α β l (m:K) x y hl (Nat.cast_ne_zero.mpr hm) h0 h1 _ _ roots hp hd poly sep V z Z hh
      arith recip φ u _ hfac low F ω η reg coord dω hω hF hrel hdω hdη hchange hreg hu

#print axioms signedClaim.comparison
end Q484.Signed
