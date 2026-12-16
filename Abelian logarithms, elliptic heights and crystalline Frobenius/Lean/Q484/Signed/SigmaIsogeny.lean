import Q484.Signed.SigmaCurve
import Q484.Signed.SigmaRegular
import Q484.Signed.SigmaOrigin

namespace Q484.Signed
open PowerSeries

variable {K A M : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [AddCommGroup A] [DecidableEq A] [CommGroup M]
    (kernel : AddSubgroup A) [Fintype kernel] [DecidablePred (· ∈ kernel)]
    (ord : A → M →* Multiplicative ℤ) (scalar : M) (factor : kernel → M)
    (hscalar : ∀ P, ord P scalar = 1)
    (hfactor : ∀ P, ∀ T : kernel, T ≠ 0 → (ord P (factor T)).toAdd =
      (if P = (T : A) then (1 : ℤ) else 0) +
      (if P = -(T : A) then 1 else 0) - 2 * (if P = 0 then 1 else 0))
    (expansion : A → PowerSeries K)
    (hlocal : ∀ P, ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (ord P (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0, factor T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ kernel then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      expansion P = -2 * xf + 2 * C (Fintype.card kernel : K) * xi - (X * derivative L - L))


include hscalar hfactor hlocal in
theorem sigma_isogeny {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → A → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {F G f g N D B U W L : PowerSeries K}
    (hF : F = X * f) (hG : G = X * g) (hf : sigmaEven f) (hg : sigmaEven g)
    (hcf : constantCoeff f = l) (hcg : constantCoeff g = 1)
    (hN : sigmaEven N) (hcN : constantCoeff N = l ^ 2)
    (hD : D = X ^ (2 * (Fintype.card kernel) - 2)) (hn : 0 < (Fintype.card kernel))
    (he : B * D = N * G ^ (2 * (Fintype.card kernel))) (hl : l ≠ 0)
    (h₁ : X^2 * sigmaCurv F = U * F^2) (h₂ : X^2 * sigmaCurv G = W * G^2)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * U - 2 * (Fintype.card kernel : PowerSeries K) * W -
      (X * derivative L - L) = expansion 0)
    {x S R s : K}
    (hS : HasSum (fun k : ℕ => coeff k (F^2) * x ^ k) (S^2))
    (hs : HasSum (fun k : ℕ => coeff k B * x ^ k) (R * s^(2*(Fintype.card kernel))))
    (hu : Summable (fun k : ℕ => ‖coeff k (sigmaExp (-2*l*μ)) * x ^ k‖))
    (hv : Summable (fun k : ℕ => ‖coeff k B * x ^ k‖)) :
    S^2 = R * s^(2*(Fintype.card kernel)) * NormedSpace.exp (-l * μ * x^2) := by
  have eq := sigma_regular_origin kernel ord scalar factor hscalar hfactor expansion hlocal
    expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl hclassOrigin
  have hn0 : constantCoeff N ≠ 0 := by rw [hcN]; exact pow_ne_zero 2 hl
  obtain ⟨P,Q,h₃,h₄,hlog⟩ := sigma_origin_factors hn0 hD hL
  rw [hlog] at atZero
  refine sigma_curve hF hG hf hg hcf hcg hN hcN hD hn he hl h₁ h₂ h₃ h₄ ?_ hS hs hu hv
  linear_combination atZero + eq

end Q484.Signed
