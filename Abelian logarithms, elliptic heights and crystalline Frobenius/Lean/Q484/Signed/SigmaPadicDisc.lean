import Q484.Signed.SigmaBernardiDisc
import Q484.Signed.SigmaSubstValue
import Q484.Signed.SigmaPadic
import Q484.Signed.SigmaPrimitiveRadius
import Q484.Signed.SigmaCompositionRadius

namespace Q484.Signed
open PowerSeries Filter Topology

theorem bernardi_local (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] {f : PowerSeries K} (hf : sigmaEven f)
    {A B : ℝ} (bound : ∀ n, ‖coeff n f‖ ≤ A * B ^ n) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S, SeriesValue x (bernardiSeries f) S ∧
      ‖S - x‖ < ‖x‖ := by
  obtain ⟨_,_,_,_,hprim⟩ := bernardi_primitive_radius p (x := f) bound
  obtain ⟨_,_,hc,hd,hcomp⟩ := sigma_composition_radius p
    (f := bernardiPrimitive (bernardiPrimitive (-f))) (by simp) hprim
  exact bernardi_disc hf hc hd hcomp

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
theorem sigma_padic_disc [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → A → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ rational : V, (∀ P, X ^ 2 ∣ expand rational P) → ∃ c, rational = cst c)
    (rational : V) (hexpand : expand rational = expansion) (horigin : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l v μ : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hdeg : l * v = Fintype.card kernel)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclassOrigin : cl rational = (-2 * l ^ 2) • xf + (2 * (Fintype.card kernel : K)) • η)
    {source target N L : PowerSeries K}
    (hsource : sigmaEven source) (htarget : sigmaEven target)
    (hN : sigmaEven N) (hcN : constantCoeff N = l ^ 2)
    (hl : l ≠ 0)
    (hL : L = -C ((2 * Fintype.card kernel - 2 : ℕ) : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (Fintype.card kernel : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = expansion 0)
    {A₁ B₁ A₂ B₂ A₃ B₃ : ℝ}
    (bs : ∀ i, ‖coeff i source‖ ≤ A₁ * B₁ ^ i)
    (bt : ∀ i, ‖coeff i target‖ ≤ A₂ * B₂ ^ i)
    (bn : ∀ i, ‖coeff i N‖ ≤ A₃ * B₃ ^ i) (hb : 0 ≤ B₃) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S s R : K,
      SeriesValue (l * x) (bernardiSeries target) S ∧
      SeriesValue x (bernardiSeries source) s ∧
      SeriesValue x N (R * x ^ (2 * Fintype.card kernel - 2)) ∧
      ‖S - l * x‖ < ‖l * x‖ ∧ ‖s - x‖ < ‖x‖ ∧
      S ^ 2 = R * s ^ (2 * Fintype.card kernel) * NormedSpace.exp (-l * μ * x ^ 2) ∧
      ‖NormedSpace.exp (-l * μ * x ^ 2) - 1‖ < 1 := by
  have hscale : Tendsto (fun x : K => l * x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : K => l * x) := by fun_prop
    simpa only [mul_zero] using h.tendsto 0
  have small : ∀ᶠ x : K in 𝓝 0, (p : ℝ) * ‖-l * μ * x ^ 2‖ < 1 / 2 :=
    (show Continuous (fun x : K => (p : ℝ) * ‖-l * μ * x ^ 2‖) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  have hnorm : ∀ᶠ x : K in 𝓝 0, ‖x‖ * B₃ < 1 :=
    (show Continuous (fun x : K => ‖x‖ * B₃) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨g,hg,_,_⟩ := bernardi_series_factor hsource
  let n := 2 * Fintype.card kernel
  let B := N * g ^ n * X ^ 2
  have he : B * X ^ (n - 2) = N * bernardiSeries source ^ n := by
    have hn : 2 ≤ n := Nat.mul_le_mul_left 2 Fintype.card_pos
    unfold B
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hn,hg,mul_pow]
    ring
  filter_upwards [bernardi_local p hsource bs, hscale.eventually (bernardi_local p htarget bt),
    small,hnorm] with x hs ht he₀ hn
  intro hx
  obtain ⟨s,hs,hs'⟩ := hs hx
  obtain ⟨S,hS,hS'⟩ := ht (mul_ne_zero hl hx)
  have hv : SeriesValue x N (∑' k, coeff k N * x ^ k) :=
    ⟨sigma_hasSum hb (a := fun k => coeff k N) bn hn,
      sigma_absolute hb (a := fun k => coeff k N) bn hn⟩
  have hr := hv.normalize_denominator hx (Fintype.card kernel)
  refine ⟨S,s,_,hS,hs,hr,hS',hs',?_⟩
  exact sigma_padic kernel ord scalar factor hscalar hfactor expansion hlocal p
    expand cst regular_constant rational hexpand horigin cl hω hp hdeg hcl hclassOrigin
    hsource htarget hN hcN he hl hL atZero hx hS.subst_linear hs hr he₀

end Q484.Signed


