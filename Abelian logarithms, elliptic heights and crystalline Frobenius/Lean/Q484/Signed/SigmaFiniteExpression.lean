import Q484.Signed.SigmaDoublePoles
import Q484.Signed.SigmaExpansionExpression
import Q484.Signed.SigmaLocalScale
import Q484.Signed.SigmaDenOrigin
namespace Q484.Signed
open PowerSeries Q484.Crystal WeierstrassCurve.Affine
variable {K U A : Type*} [Field K] [CharZero K] [DecidableEq K]
    [Field U] [Algebra K U] [Field A] [Algebra K A]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]

theorem sigma_finite_expression
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K)
    (F' : E'.toAffine.Point → A →ₐ[K] LaurentSeries K)
    (x y den : U) (x' : A) (δ : U → U) (l : Kˣ) (target : PowerSeries K)
    (h0 : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F' 0 x' =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * target))
    (hfin : ∀ a b : K, ∀ h : E'.toAffine.Nonsingular a b,
      traceExpansion (F' (Point.some a b h) x') a)
    (hsrc : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      traceExpansion (F (Point.some a b h) x) a)
    (P : E.toAffine.Point) (hP : P ≠ 0)
    (hf : F P y = sigmaLaurentScale l (F' (f P) x'))
    (hd : ∀ z (j : ℤ), (F P (δ z)).coeff (j-1) = (j : K) * (F P z).coeff j)
    (hden : ∃ u : PowerSeries K, constantCoeff u ≠ 0 ∧ F P den =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u)) :
    ∃ (u L vf vi : PowerSeries K), constantCoeff u ≠ 0 ∧
      L * (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u) =
        X * derivative (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u) ∧
      algebraMap (PowerSeries K) (LaurentSeries K)
        (-2 * (C (if P ∈ f.ker then 1 else 0) + X^2*vf) +
          2 * C (Fintype.card f.ker : K) * (X^2*vi) - (X * derivative L - L)) =
        algebraMap (PowerSeries K) (LaurentSeries K) (X^2) *
          F P ((-2 * (l : K)^2) • y + (2 * (Fintype.card f.ker : K)) • x - δ (δ den / den)) := by
  obtain ⟨u,hu,he⟩ := hden
  obtain ⟨L,hL,hlog⟩ := sigma_laurent_log (F P) δ den
    (2*(if P ∈ f.ker then 1 else 0)) 0 u hu (by simpa using he) hd
  obtain ⟨vf,hvf⟩ := sigma_scale_kernel f F' x' target h0 hfin l P
  rw [← hf] at hvf
  have hxi : ∃ vi : PowerSeries K, algebraMap (PowerSeries K) (LaurentSeries K) vi = F P x := by
    cases P with
    | zero => exact (hP rfl).elim
    | some a b h =>
      obtain ⟨vi,hvi,_⟩ := hsrc a b h
      exact ⟨vi,hvi⟩
  obtain ⟨vi,hvi⟩ := hxi
  refine ⟨u,L,vf,vi,hu,?_,?_⟩
  · have hone : derivative (1 : PowerSeries K) = 0 := by
      simpa using (PowerSeries.derivative_C (1 : K))
    simpa [hone] using hL
  · exact sigma_expansion_expression (F P) δ den x y l (Fintype.card f.ker) _ _ _ hvf
      (by rw [map_mul, hvi]) hlog

end Q484.Signed
