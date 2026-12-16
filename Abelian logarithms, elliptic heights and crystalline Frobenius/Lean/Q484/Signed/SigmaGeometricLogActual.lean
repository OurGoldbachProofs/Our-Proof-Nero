import Q484.Signed.SigmaGeometricLog
import Q484.Signed.SigmaGeometricLogPoint
import Q484.Signed.CMVeloAvoid
namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal
universe u
set_option maxHeartbeats 3000000 in
theorem sigma_geometric_log_actual
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] 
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
    (δ : Derivation K U U)
    (dx : δ x = 2*y) (dy : δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄)
    (hder : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : K) * (F q z).coeff j)
    (a b : K) (h : E.toAffine.Nonsingular a b) (hP : Point.some a b h ∉ f.ker) :
    -2 * (l : K)^2 * sigmaPointX (f (Point.some a b h)) + 2 * (Fintype.card f.ker : K) * a -
      (∑ T ∈ (Finset.univ : Finset f.ker).erase 0,
        let t := sigmaPointX (T : E.toAffine.Point)
        (2 * (3*a^2 + 2*E.a₂*a + E.a₄) * (a - t) - 4*b^2)/(a - t)^2) =
      sigmaKernelConstant f.ker (l : K) source target := by
  have hlog := sigma_geometric_log_eq f F F' x y x' l source target h1 h3 h1' h3'
    hsource htarget ox oy src gen hx hx' charts charts' pull δ dx dy hder
  refine sigma_geometric_log_point f (F (Point.some a b h)) x y (algebraMap A U x') l
    source target δ dy hlog a b _ (charts a b h).1 (charts a b h).2 ?_ ?_
  · rw [pull]
    have hn : f (Point.some a b h) ≠ 0 := hP
    cases eq : f (Point.some a b h) with
    | zero => exact (hn eq).elim
    | some i j hij =>
      obtain ⟨w,hw,hc⟩ := charts' i j hij
      rw [← hw, sigmaLaurentScale_series]
      exact ⟨_, rfl, (Q484.Mixed.scaleSeries_constantCoeff l w).trans hc⟩
  · exact cm_velo_avoid f (Point.some a b h) hP

end Q484.Signed
