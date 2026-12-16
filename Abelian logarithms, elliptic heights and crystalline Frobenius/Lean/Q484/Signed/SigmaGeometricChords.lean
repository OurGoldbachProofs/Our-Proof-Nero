import Q484.Signed.SigmaGeometric
import Q484.Signed.SigmaChartCoefficients
import Q484.Signed.SigmaChartDerivatives
import Q484.Signed.SigmaKahlerGenerator
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3000000 in
theorem sigma_isogeny_of_chords
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    {U A : Type u} [Field U] [Algebra K U] [Field A] [Algebra K A]
    [Algebra A U] [IsScalarTower K A U]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K)
    (F' : E'.toAffine.Point → A →ₐ[K] LaurentSeries K)
    (x y : U) (x' : A) (l : Kˣ)
    (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (ox : (F 0 x).order = -2) (oy : (F 0 y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * source))
    (hx' : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F' 0 x' =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * target))
    (charts : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      traceExpansion (F (Point.some a b h) x) a ∧ traceExpansion (F (Point.some a b h) y) b)
    (charts' : ∀ a b : K, ∀ h : E'.toAffine.Nonsingular a b,
      traceExpansion (F' (Point.some a b h) x') a)
    (pull : ∀ P, F P (algebraMap A U x') = sigmaLaurentScale l (F' (f P) x'))
    (ht : -(F 0 x)/F 0 y = algebraMap (PowerSeries K) (LaurentSeries K) hsource.t)
    (chord : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      chordEquations (E.map (algebraMap K (LaurentSeries K))) (F 0 x) (F 0 y)
        (algebraMap K (LaurentSeries K) a) (algebraMap K (LaurentSeries K) b)
        (F (Point.some a b h) x) (F (Point.some a b h) y))
    (y' : A)
    (hω : KaehlerDifferential.map K K A U (sigmaInvariantForm K x' y') =
      (l : K) • sigmaInvariantForm K x y)
    (hmap : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P)) :
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    formsRestrict K A U (sigmaDifferentialClass (sigmaInvariantForm K x' y') x') =
      ((Fintype.card f.ker : K) / (l : K)) • sigmaDifferentialClass (sigmaInvariantForm K x y) x +
      μ • sigmaDifferentialClass (sigmaInvariantForm K x y) 1 ∧
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint ((l : K) * z) Q ∧ ∃ S s : K,
      SeriesValue ((l : K) * z) (bernardiSeries target) S ∧ SeriesValue z (bernardiSeries source) s ∧
      ‖S - (l : K) * z‖ < ‖(l : K) * z‖ ∧ ‖s - z‖ < ‖z‖ ∧
      S ^ 2 = ((l : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card f.ker) *
        NormedSpace.exp (-(l : K) * μ * z ^ 2) ∧
      ‖NormedSpace.exp (-(l : K) * μ * z ^ 2) - 1‖ < 1 := by
  obtain ⟨δ,hδ,dx,dy⟩ := sigma_kahler_generator E (F 0) x y h1 h3 ox oy src gen
  have hder (q : E.toAffine.Point) :=
    sigma_chart_derivatives (sigmaLaurentD K) sigmaLaurentD_series E h1 h3
      hsource F x y ox oy src hx ht chord q
  exact sigma_isogeny_geometric p f F F' x y x' l source target h1 h3 h1' h3' hsource htarget
    ox oy src gen hx hx' charts charts' pull _ _ δ hδ dx dy hω
    (fun q => sigma_chart_coefficients (F q) δ x y E.a₂ E.a₄ gen dx dy (hder q).1 (hder q).2)
    hmap

end Q484.Signed
