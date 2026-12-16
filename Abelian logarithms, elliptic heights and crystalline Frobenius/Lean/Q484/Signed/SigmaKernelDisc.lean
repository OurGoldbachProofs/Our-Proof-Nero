import Q484.Signed.SigmaPadicDisc
import Q484.Signed.SigmaNumerator
import Q484.Signed.SigmaNumeratorValue

namespace Q484.Signed
open PowerSeries Filter Topology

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
theorem sigma_kernel_disc [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → A → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {source target N L : PowerSeries K}
    (hsource : sigmaEven source) (htarget : sigmaEven target)
    (t : kernel → K) (num : N = sigmaNumerator (Finset.univ.erase 0) l t source)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    {A₁ B₁ A₂ B₂ : ℝ}
    (bs : ∀ i, ‖coeff i source‖ ≤ A₁ * B₁ ^ i)
    (bt : ∀ i, ‖coeff i target‖ ≤ A₂ * B₂ ^ i)
    (hb : 0 ≤ B₁) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S s a : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧
      SeriesValue x (bernardiSeries source) s ∧
      SeriesValue x source a ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = (l ^ 2 * ∏ T ∈ (Finset.univ : Finset kernel).erase 0,
        ((x⁻¹) ^ 2 + a - t T)) * s ^ (2 * Fintype.card kernel) *
        NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  subst N
  obtain ⟨hN,hcN,_,_,hd,bn⟩ := sigma_numerator (Finset.univ.erase 0) l t hsource bs
  have disc := sigma_padic_disc kernel ord scalar factor hscalar hfactor expansion hlocal p
    expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl hclassOrigin
    hsource htarget hN hcN hl hL atZero bs bt bn hd
  have hnorm : ∀ᶠ x : K in 𝓝 0, ‖x‖ * B₁ < 1 := by
    exact (show Continuous (fun x : K => ‖x‖ * B₁) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [disc,hnorm] with x he hn
  intro hx
  obtain ⟨S,s,R,hS,hs,hR,hS',hs',h,hu⟩ := he hx
  have hv : SeriesValue x source (∑' k, coeff k source * x ^ k) :=
    ⟨sigma_hasSum hb (a := fun k => coeff k source) bs hn,
      sigma_absolute hb (a := fun k => coeff k source) bs hn⟩
  have hm := sigma_numerator_value l t hv hx
    (N := sigmaNumerator (Finset.univ.erase 0) l t source) rfl
  have hreq := mul_right_cancel₀ (pow_ne_zero _ hx) (hR.1.unique hm.1)
  rw [hreq] at h
  exact ⟨S,s,_,hS,hs,hv,hS',hs',h,hu⟩

end Q484.Signed

