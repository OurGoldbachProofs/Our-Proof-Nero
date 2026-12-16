import Q484.Main.ArithmeticTowers
import Q484.Main.JetControl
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
theorem rebase_control (E : VectorExtension A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (eₚ : (Fin n → M) → E.ambientPoints M)
    (Z : E.total.left.Opens) (J : Type) [Fintype J] (Y : J → Γ(E.total.left,Z))
    (H δ : ℝ) (x y : fieldSource K ⟶ E.total)
    (hx : pointSupport E.total x ∈ Z) (hy : pointSupport E.total y ∈ Z)
    (h : jetControl E params good eₚ (receivingRegular E Z Y hx) H δ) :
    jetControl E params good eₚ (receivingRegular E Z Y hy) H δ := by
  intro D hD L _ _ _ τ z hz σ hv
  have hh : SectionDirectionsL (E := E) (receivingRegular E Z Y hx) params good D := by
    refine ⟨hD.1, ?_⟩
    intro R _ _ t ht a i
    have eq : Q484.Mixed.translatedSectionChartL (E := E) (receivingRegular E Z Y hx) t ht a =
        Q484.Mixed.translatedSectionChartL (E := E) (receivingRegular E Z Y hy) t ht a := by
      unfold Q484.Mixed.translatedSectionChartL
      dsimp only [Q484.TangentBase.baseChart, pullChart, receivingRegular]
    rw [eq]
    exact hD.2 R t ht a i
  exact h D hh τ z hz σ hv

include ac nf in
/-- The radius for the torsion expansions is fixed before choosing the
mark, the polynomial relation, the division fields or the sample size. -/
theorem arithmetic_jet_disk (E : VectorExtension A)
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
    [IsUltrametricDist M] (hexp : complexExponential E exp)
    (data : arithmeticTowers (Ω := Ω) E params good exp basis p place eₚ l) :
    ∃ (Z : E.total.left.Opens) (J : Type) (_ : Fintype J) (Y : J → Γ(E.total.left,Z)) (H : ℝ),
    0 < H ∧ IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) Y) ∧
    ∃ (d : ℕ) (F : A.variety.left ⟶ space (Veronese.Coord (Fin d)) K),
      IsClosedImmersion F ∧ F ≫ projection (Veronese.Coord (Fin d)) K = A.variety.hom ∧
      F ⁻¹ᵁ U K none ≠ ⊥ ∧ Nonempty (F ⁻¹ᵁ U K none) ∧
      Z = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K none) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → M, ‖x‖ ≤ δ → ‖y‖ ≤ δ → eₚ (x + y) = eₚ x + eₚ y) ∧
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
          (receivingRegular E Z Y hx) H ∧
        jetControl E params good eₚ (receivingRegular E Z Y hx) H δ := by
  obtain ⟨Z,J,hJ,Y,H,hH,haff,hgen,⟨d,F,closed,hF,hn,hne,hZ⟩,select⟩ := data
  obtain ⟨R₀,_,_,_,_,_,_,_,_,r₀,hx₀,_⟩ := select Set.univ Filter.univ_mem
  obtain ⟨δ,hδ,hle,hadd,series⟩ :=
    jetControl_exists E params good eₚ (receivingRegular E Z Y hx₀) H p hc he he0 ha hd han
      hexp haff hgen hH
  refine ⟨Z,J,hJ,Y,H,hH,haff,hgen,d,F,closed,hF,hn,hne,hZ,δ,hδ,hle,hadd,?_⟩
  intro W hW
  obtain ⟨R,f,hdense,hf,hz,heq,small,div,recv,r,hx,model,tower⟩ :=
    select (W ∩ Metric.ball 0 (δ / 2)) (inter_mem hW (Metric.ball_mem_nhds _ (by positivity)))
  refine ⟨R,f,hdense,hf,hz,heq,?_,div,recv,r,hx,model,tower,?_⟩
  · intro t ht
    exact ⟨(small t ht).1, by simpa only [Metric.mem_ball, dist_zero_right] using (small t ht).2⟩
  · exact rebase_control E params good eₚ Z J Y H δ _ _ hx₀ hx series

end Q484.Main
