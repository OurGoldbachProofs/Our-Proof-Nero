import Q484.SignedFull.Unified
import Q484.SignedFull.RawInterpolation

namespace Q484.Signed
open PowerSeries Module Filter
open scoped Topology
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
universe uD uΓ uR uSha uK uL uM
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)

def signedArithmetic (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    {Γ : Type uΓ} {R : Type uR} {P : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup R]
    [DistribMulAction Γ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [AddCommGroup P] (away : AddSubgroup (Γ → R)) (locInf : (Γ → R) → P)
    (hloc : ∀ a b, a ∈ signedCocycles Γ R → b ∈ signedCocycles Γ R →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ P →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ R m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha] : Prop :=
    let S := selmerStrictGroup away locInf hloc
    let B := fun i => ↥(selmerSignedGroup away locInf tate (col i) hloc)
    let N := KummerChar S
    let inc := fun i => selmerStrictInclusion away locInf hloc tate (col i)
    let loc := fun i => selmerStrictLoc away locInf hloc tate (col i) hz
    ∀ [Module (PowerSeries ℤ_[p]) N] (perfect : Function.Surjective tate) (hr : 0 < rkMW)
    {K : Type 0} {L : Type 0} {W τ : Type 0} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    [AddCommGroup W] [Module L W]
    [Fintype τ] [DecidableEq τ]
    [TopologicalSpace L] [T2Space L]
    (V Z f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries ℤ_[p]} (e : ℕ)
    (roots : Fin 2 → L)
    (poly : ∀ i, roots i ^ 2 - algebraMap K L (aₚ : K) * roots i + algebraMap K L (p : K) = 0)
    (sep : roots 0 ≠ roots 1)
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j = f 0 * sprungColumns A roots 0 j + f 1 * sprungColumns A roots 1 j)
    {M : Type 0}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (surj : ∀ i, Function.Surjective (col i))
    (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
      (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
    (lin : ∀ j (r : PowerSeries ℤ_[p]) (z : D),
      kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z))
    (dual : ∀ i, f i ≠ 0 → ∀ z,
      (∀ b, tate z (loc i b) = 0) ↔ ∃ m, col i (restriction m) = col i z)
    (htor : Module.IsTorsion (PowerSeries ℤ_[p]) N)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g)
    {Frac : Type 0} [Field Frac] (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C (φ ((p : ℤ_[p]) ^ e)) * f i)
    (fraction : ∀ i, emb (V i) = emb (C (φ ((p : ℤ_[p]) ^ e))) * emb (Z i) *
      emb (PowerSeries.map φ g) / emb (PowerSeries.map φ h))
    (Q : MW →ₗ[ℚ] L) (T : MW →ₗ[ℚ] MW →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (base : Basis (Fin rkMW) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin rkMW → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    {U : Submodule ℚ MW} (basis : Basis τ ℚ U)
    (q : (Fin (finrank ℚ MW)) → L) (H : Sym2 (Fin (finrank ℚ MW)) → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (entries : Sum.elim q H = directionEntries Q T hs (mordell_basis Wq.Point base points lifted).choose)
    (α β d : K) (x y : L)
    {ι : Type 0} (bad : Finset ι) (tamagawa : ι → ℕ) (logarithm : L)
    (hc : ∀ v ∈ bad, 0 < tamagawa v) (hlog : logarithm ≠ 0)
    (hd : d ≠ 0)
    (limit : ∀ k i j, Tendsto (fun n => coeff k (sprungApprox p (aₚ : L) n i j))
      atTop (𝓝 (coeff k (A i j))))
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
    (raw : ∀ c : K, c = 0 ∨ c = 1 → pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det /
          (algebraMap K L ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : K))^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card (Fin (finrank ℚ MW)) - 1))
    {δ : Type 0} [Fintype δ] [DecidableEq δ]
    (C₀ : Matrix (Fin (finrank ℚ MW)) δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (ac : Finite Sha →
      (Matrix.transpose C₀ * (algebraMap K L (-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ MW))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW)))) •
        (((1-F)^2 : Module.End L W) reg)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}),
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
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q T basis i = t * corrected i) ↔ U = ⊤))

theorem signedArithmetic.intro (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    {Γ : Type uΓ} {R : Type uR} {P : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup R]
    [DistribMulAction Γ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [AddCommGroup P] (away : AddSubgroup (Γ → R)) (locInf : (Γ → R) → P)
    (hloc : ∀ a b, a ∈ signedCocycles Γ R → b ∈ signedCocycles Γ R →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ P →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ R m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < p) (ha : (p : ℤ) ∣ aₚ)
    (claim : signedClaim.{uD,_,uSha,0,0,0,max uΓ uR,0} p aₚ D col
      (fun i => ↥(selmerSignedGroup away locInf tate (col i) hloc)) σ ξ Sha rkMW) :
    signedArithmetic Wq p aₚ D col away locInf hloc tate hz σ ξ Sha := by
  unfold signedArithmetic
  intro S B N inc loc _ perfect hr K L W τ _ _ _ _ _ φ hφ _ _ _ _ _ _
  intro V Z f A h g e roots poly sep decomp M _ _ _ rank κ restriction surj hsmul lin dual
  intro htor lenH lenG Frac _ emb hemb coleman fraction Q T hs base points lifted U basis
  intro q H hi entries α β d x y ι bad tamagawa logarithm hc hlog hd limit low F ω η reg
  intro coord dω hω hF hrel hdω hdη hchange hreg pair pω pη pωη pηω raw δ _ _ C₀ hinj hker ac sprung
  exact selmer_mordell_signed Wq p aₚ D col away locInf hloc tate hz perfect σ ξ Sha hr
    claim hp ha φ hφ V Z f A e roots poly sep decomp rank κ restriction surj hsmul lin dual
    htor lenH lenG emb hemb coleman fraction Q T hs base points lifted basis q H hi entries
    α β d x y bad tamagawa logarithm hc hlog hd limit low F ω η reg coord dω hω hF hrel hdω hdη
    hchange hreg pair pω pη pωη pηω (raw_interpolation q H _ ω η reg pair pω raw)
    C₀ hinj hker ac sprung

#print axioms signedArithmetic.intro
end Q484.Signed
