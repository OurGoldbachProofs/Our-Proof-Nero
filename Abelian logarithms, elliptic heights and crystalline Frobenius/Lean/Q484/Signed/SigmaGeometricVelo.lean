import Q484.Signed.SigmaGeometricLogActual
import Q484.Signed.SigmaVeloPoint
namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal
universe u
set_option maxHeartbeats 3000000 in
theorem sigma_geometric_velo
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
    (hder : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : K) * (F q z).coeff j) :
    ∀ P : E.toAffine.Point, f P ≠ 0 →
      (veloA f.ker (veloConstant f.ker (sigmaKernelConstant f.ker (l : K) source target))).eval
        (sigmaPointX P) / (veloB f.ker (l : K)).eval (sigmaPointX P) = sigmaPointX (f P) := by
  intro P hp
  cases P with
  | zero => exact (hp (map_zero f)).elim
  | some a b h =>
    exact sigma_velo_point f.ker h1 h3 (sigmaKernelConstant f.ker (l : K) source target)
      (l : K) a b (sigmaPointX (f (Point.some a b h))) l.ne_zero h
      (cm_velo_avoid f (Point.some a b h) hp)
      (sigma_geometric_log_actual f F F' x y x' l source target h1 h3 h1' h3'
        hsource htarget ox oy src gen hx hx' charts charts' pull δ dx dy hder a b h hp)

end Q484.Signed
