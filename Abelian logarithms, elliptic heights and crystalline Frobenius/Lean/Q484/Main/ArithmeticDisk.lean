import Q484.Main.ArithmeticTowers
import Q484.AddGauss.Fixed
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
include ac nf in
/-- The radius for the torsion expansions is fixed before choosing the
mark, the polynomial relation, the division fields or the sample size. -/
theorem arithmetic_disk (E : VectorExtension A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    [NormedAlgebra ℚ_[p] M] [CompleteSpace M] [IsAlgClosed M]
    (hc : E.goodParameters params)
    (he : ContinuousAt eₚ 0) (he0 : eₚ 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → M) × (Fin n → M)), eₚ (z.1 + z.2) = eₚ z.1 + eₚ z.2)
    (hd : HasFDerivAt (E.ambientCoord params ∘ eₚ) (ContinuousLinearMap.id M (Fin n → M)) 0)
    (han : AnalyticAt M (E.ambientCoord params ∘ eₚ) 0)
    (cor : corpetModel) (dense : Dense {z : M | IsAlgebraic ℚ_[p] z})
    (data : arithmeticTowers (Ω := Ω) E params good exp basis p place eₚ l) :
    ∃ (Z : E.total.left.Opens) (J : Type) (_ : Fintype J) (Y : J → Γ(E.total.left,Z)) (H : ℝ),
    0 < H ∧ IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) Y) ∧
    ∃ (d : ℕ) (F : A.variety.left ⟶ space (Veronese.Coord (Fin d)) K),
      IsClosedImmersion F ∧ F ≫ projection (Veronese.Coord (Fin d)) K = A.variety.hom ∧
      F ⁻¹ᵁ U K none ≠ ⊥ ∧ Nonempty (F ⁻¹ᵁ U K none) ∧
      Z = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K none) ∧
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      (∀ (T : E.ambientPoints M) (N : ℕ), 0 < N →
        ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ F) none →
        ∃ hm : ∀ z : Fin n → M, ‖z‖ ≤ δ →
          (T + eₚ z).toMul.left (⊥ : PrimeSpectrum M) ∈ Z,
        ∀ j, ∃ b : (Fin n → ℕ) → M, (∀ a, ‖b a‖ * δ ^ (∑ i, a i) ≤ B) ∧
          ∀ z : Fin n → M, ∀ hz : ‖z‖ ≤ δ,
          Summable (fun a => ‖b a * ∏ i, z i ^ a i‖) ∧
          ambientEval Z (T + eₚ z).toMul (hm z hz) (Y j) =
            ∑' a, b a * ∏ i, z i ^ a i) ∧
    ∀ W ∈ 𝓝 (0 : Fin n → M),
      ∃ (R : E.points) (f : MvPolynomial (Fin n) ℚ),
      DenseRange (fun j : ℤ => pointSupport A.variety
        (j • E.project (fieldSource K) R).toMul) ∧
      f ≠ 0 ∧ aeval (l R) f = 0 ∧
      eₚ (l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
      (∀ t : M, ‖t‖ ≤ 1 → t • l R ∈ W ∧ ‖t • l R‖ < δ / 2) ∧
      (∀ N : ℕ, ¬ p ∣ N →
        N • eₚ ((N : M)⁻¹ • l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
        ∀ j : ℕ, eₚ (((j : M) / (N : M)) • l R) = j • eₚ ((N : M)⁻¹ • l R)) ∧
      uniformReceiving (Ω := Ω) E eₚ (l R) Z Y H p R ∧
      ∃ (r : ℤ) (hx : pointSupport E.total (r • R).toMul ∈ Z),
        sampledModelBound (receivingRegular E Z Y hx) params good R ∧
        arithmeticTower (Ω := Ω) E R params good exp basis f p place eₚ (l R)
          (receivingRegular E Z Y hx) H := by
  obtain ⟨Z,J,hJ,Y,H,hH,haff,hgen,⟨d,F,closed,hF,hn,hne,hZ⟩,select⟩ := data
  obtain ⟨B,δ,hB,hδ,series⟩ :=
    Q484.AddGauss.fixed_gauss p M E params hc eₚ he he0 ha hd han F hF none Z hZ.ge
      haff Y hgen cor dense
  refine ⟨Z,J,hJ,Y,H,hH,haff,hgen,d,F,closed,hF,hn,hne,hZ,B,δ,hB,hδ,series,?_⟩
  intro W hW
  obtain ⟨R,f,hdense,hf,hz,heq,small,rest⟩ :=
    select (W ∩ Metric.ball 0 (δ / 2)) (inter_mem hW (Metric.ball_mem_nhds _ (by positivity)))
  refine ⟨R,f,hdense,hf,hz,heq,?_,rest⟩
  intro t ht
  exact ⟨(small t ht).1, by simpa only [Metric.mem_ball, dist_zero_right] using (small t ht).2⟩

end Q484.Main
