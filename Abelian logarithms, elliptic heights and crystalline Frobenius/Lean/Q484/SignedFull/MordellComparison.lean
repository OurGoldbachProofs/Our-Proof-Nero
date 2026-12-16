import Q484.SignedFull.Comparison
import Q484.SignedFull.MordellIndex
import Q484.SignedFull.RawPair
import Q484.SignedFull.Strict

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
universe uD uB uSha uK uL uM uN
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)

theorem signedClaim.mordellComparison (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (B : Fin 2 → Type uB) [∀ i, AddCommGroup (B i)] (σ : ∀ i, B i ≃+ B i)
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (B i))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha] (hr : 0 < rkMW)
    (claim : signedClaim.{uD,uB,uSha,uK,uL,uM,uN,0} p aₚ D col B σ ξ Sha rkMW) (hp₂ : 2 < p) (hap : (p : ℤ) ∣ aₚ)
    {K : Type uK} {L : Type uL} {W τ : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    [AddCommGroup W] [Module L W]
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
    (Q : MW →ₗ[ℚ] L) (T : MW →ₗ[ℚ] MW →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (base : Basis (Fin rkMW) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin rkMW → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    {U : Submodule ℚ MW} (basis : Basis τ ℚ U)
    (q : (Fin (finrank ℚ MW)) → L) (H : Sym2 (Fin (finrank ℚ MW)) → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (entries : Sum.elim q H = directionEntries Q T hs (mordell_basis Wq.Point base points lifted).choose)
    (α β d : K) (x y : L)
    {ι : Type*} (bad : Finset ι) (tamagawa : ι → ℕ) (logarithm : L)
    (hc : ∀ v ∈ bad, 0 < tamagawa v) (hlog : logarithm ≠ 0)
    (hd : d ≠ 0)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L (aₚ : K))] *
        (!![algebraMap K L (aₚ : K), algebraMap K L (p : K); -1, 0])⁻¹) *ᵥ ![1, -(roots j)⁻¹])
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), signedRowCoeff k V = 0)
    (F : Module.End L W) (ω η reg : W) (coord dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (algebraMap K L (aₚ : K)/algebraMap K L (p : K)) • F ω -
      (1/algebraMap K L (p : K)) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (hchange : F ω = algebraMap K L α • ω + algebraMap K L β • η)
    (hreg : coord reg = ![x,y])
    (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = algebraMap K L d) (pηω : pair η ω = -algebraMap K L d)
    (raw : ∀ c : K, pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det /
          (algebraMap K L ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : K))^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card (Fin (finrank ℚ MW)) - 1))
    {δ : Type*} [Fintype δ] [DecidableEq δ]
    (C₀ : Matrix (Fin (finrank ℚ MW)) δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (ac : Finite Sha →
      (Matrix.transpose C₀ * (algebraMap K L (-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ MW))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW)))) •
        (((1-F)^2 : Module.End L W) reg)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}) 
    :
    (
    (∀ i, (ξ i).order = rkMW ↔ Finite Sha) ∧
    (Finite Sha → ∀ i, (Finite (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).ker ∧
      Finite ((B i ⧸ ((σ i).toAddMonoidHom - AddMonoidHom.id (B i)).range) ⧸
        (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).range)) ∧
      ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
        Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar (B i))
          ≃ₗ[Localization I.primeCompl] (Fin rkMW → Localization I.primeCompl ⧸
            Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X}))) ∧
    AlgebraicIndependent K (fun j : Bool =>
      if j then signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
        (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))
      else signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
        (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K)))) ∧
    (Finite Sha →
    (∀ i, (ξ i).order = Fintype.card (Fin (finrank ℚ MW))) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ MW))) (PowerSeries.map φ (ξ 0)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ MW))) (PowerSeries.map φ (ξ 1)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card (Fin (finrank ℚ MW)) ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) /
        (algebraMap K L (2-(aₚ : K)) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    AlgebraicIndependent K f)) ∧
    (Finite Sha → ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord (algebraMap K L (p : K)) (algebraMap K L (aₚ : K)) (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      let corrected := fun i : Bool => if i then -(dω w 1) else dω w 0
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q T ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q T basis i = t * corrected i) ↔ U = ⊤)) := by
  obtain ⟨hne,hE⟩ := mordell_positive Wq.Point hr
  letI : Nonempty (Fin (finrank ℚ MW)) := hne
  have hl : (-2/d : K) ≠ 0 := div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd
  have ht := mordell_torsion_ne Wq.Point
  have hsreg := strictAC q H hi (algebraMap K L (-2/d))
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hl) 0 C₀ hinj hker
  simp only [zero_smul, add_zero] at hsreg
  have hr' : reg = x • ω + y • (algebraMap K L α • ω + algebraMap K L β • η) := by
    rw [← hchange]
    apply coord.injective
    rw [hreg, map_add, map_smul, map_smul, hω, hF]
    funext i
    fin_cases i <;> simp
  rw [(mordell_index Wq.Point base points lifted).2] at raw
  have hpair := fun c => rawRegulatorPair q H α β d c hd _ x y ω η reg pair pω pη pωη pηω hr' (raw c)
  have h0 := hpair 0
  have h1 := hpair 1
  simp only [map_zero, mul_zero, sub_zero, zero_smul, add_zero] at h0
  simp only [map_one, mul_one, one_smul] at h1
  exact signedClaim.comparison p aₚ D col B σ ξ Sha rkMW claim hp₂ hap φ hφ V z Z f A e
    roots poly sep arith recip decomp rank κ restriction surj k pt htor lenH lenG compare
    Q T hs (mordell_basis Wq.Point base points lifted).choose hE basis q H hi entries α β (-2/d) tors x y _ tors logarithm (Finset.prod_pos hc)
    (Nat.pos_of_ne_zero (mordell_torsion_ne Wq.Point)) hlog hl ht hA h0 h1 low F ω η reg
    coord dω hω hF hrel hdω hdη hchange hreg (fun h => ac h hsreg) sprung (by rw [Fintype.card_fin,mordell_finrank])

#print axioms signedClaim.mordellComparison
end Q484.Signed
