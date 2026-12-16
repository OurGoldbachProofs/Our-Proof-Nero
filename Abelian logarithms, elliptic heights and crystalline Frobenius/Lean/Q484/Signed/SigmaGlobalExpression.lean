import Q484.Signed.SigmaFiniteExpression
import Q484.Signed.SigmaKernelOrder

namespace Q484.Signed
open PowerSeries Q484.Crystal WeierstrassCurve.Affine
variable {K U A : Type*} [NormedField K] [CharZero K] [DecidableEq K]
    [Field U] [Algebra K U] [Field A] [Algebra K A]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]

set_option maxHeartbeats 1600000 in
theorem sigma_global_expression
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K)
    (F' : E'.toAffine.Point → A →ₐ[K] LaurentSeries K)
    (x y den : U) (x' : A) (δ : U → U) (l : Kˣ) (source target N L : PowerSeries K)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * source))
    (h0 : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F' 0 x' =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * target))
    (hfin : ∀ a b : K, ∀ h : E'.toAffine.Nonsingular a b,
      traceExpansion (F' (Point.some a b h) x') a)
    (hsrc : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      traceExpansion (F (Point.some a b h) x) a)
    (hf : ∀ P, F P y = sigmaLaurentScale l (F' (f P) x'))
    (hd : ∀ P z (j : ℤ), (F P (δ z)).coeff (j-1) = (j : K) * (F P z).coeff j)
    (hden : den = algebraMap K U (l : K) ^ 2 *
      ∏ T ∈ (Finset.univ : Finset f.ker).erase 0, (x - algebraMap K U (sigmaPointX (T : E.toAffine.Point))))
    (hN : N = sigmaNumerator (Finset.univ.erase 0) (l : K)
      (fun T : f.ker => sigmaPointX (T : E.toAffine.Point)) source)
    (hL : L = -C ((2 * Fintype.card f.ker - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (hdenP : ∀ P, P ≠ 0 → ∃ u : PowerSeries K, constantCoeff u ≠ 0 ∧ F P den =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u)) :
    ∃ r : sigmaDoublePoles F,
      r.val = (-2 * (l : K)^2) • y + (2 * (Fintype.card f.ker : K)) • x - δ (δ den / den) ∧
      2 * (-(1 + (C (l : K) * X)^2 * subst (C (l : K) * X) target)) -
        2 * (Fintype.card f.ker : PowerSeries K) * (-(1 + X^2 * source)) -
        (X * derivative L - L) = sigmaLocalExpansion F r 0 ∧
      ∀ P, P ≠ 0 → ∃ (u M vf vi : PowerSeries K), constantCoeff u ≠ 0 ∧
        M * (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u) =
          X * derivative (X^(2*(if P ∈ f.ker then 1 else 0) : ℕ)*u) ∧
        sigmaLocalExpansion F r P =
          -2 * (C (if P ∈ f.ker then 1 else 0) + X^2*vf) +
            2 * C (Fintype.card f.ker : K) * (X^2*vi) - (X * derivative M - M) := by
  let z := (-2 * (l : K)^2) • y + (2 * (Fintype.card f.ker : K)) • x - δ (δ den / den)
  have he := sigma_den_origin (F 0) x den (l : K)
    (fun T : f.ker => sigmaPointX (T : E.toAffine.Point)) source N hx hden hN
  have hu : constantCoeff N ≠ 0 := by rw [hN]; simp [sigmaNumerator, l.ne_zero]
  have hlog := sigma_laurent_log_origin (F 0) δ den _ N L hu he (hd 0) hL
  have hs := sigma_scale_subst_origin l (F' 0 x') target h0
  have hf0 := hf 0
  rw [map_zero] at hf0
  rw [← hf0] at hs
  have hzero := sigma_expansion_expression (F 0) δ den x y l (Fintype.card f.ker) _ _ _ hs hx hlog
  have hloc := fun P hP => sigma_finite_expression f F F' x y den x' δ l target
    h0 hfin hsrc P hP (hf P) (hd P) (hdenP P hP)
  have hz (P : E.toAffine.Point) : ∃ b : PowerSeries K, algebraMap (PowerSeries K) (LaurentSeries K) b =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F P z := by
    by_cases hP : P = 0
    · subst P
      exact ⟨_,hzero⟩
    obtain ⟨_,_,_,_,_,_,eb⟩ := hloc P hP
    exact ⟨_,eb⟩
  let r : sigmaDoublePoles F := ⟨z,hz⟩
  refine ⟨r,rfl,?_,?_⟩
  · have h := IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (hzero.trans (sigmaLocalExpansion_spec F r 0).symm)
    rw [← h, map_natCast]
    ring
  · intro P hP
    obtain ⟨u,M,vf,vi,hc,hm,eb⟩ := hloc P hP
    exact ⟨u,M,vf,vi,hc,hm,IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      ((sigmaLocalExpansion_spec F r P).trans eb.symm)⟩
end Q484.Signed

