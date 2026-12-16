import Q484.ChartFull.Interior
import Q484.ChartFull.Rate
import Q484.ChartFull.RoundScale

namespace Q484.ChartFull
open Q484.Arch Q484.Scales MvPolynomial Filter
set_option maxHeartbeats 1500000

theorem scaled_interior {m D₀ : ℕ → ℕ} (h : PaperScale m D₀)
    {σ : Type} [Fintype σ]
    (C v w d n : ℕ) (hd : 42 ≤ d) (T : ℝ) (ht : T ≤ d)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let M := ⌈(m j:ℝ)*R^((d+1:ℕ):ℝ)⌉₊
    let D := C*(M+1)
    let bits := D * (Fintype.card σ + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let r := 1/R^v
    let W := R^w
    (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I) {Λ X : Type} (P Z : Λ → MvPolynomial σ ℂ)
      (_ : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
      (_ : ∀ u z, (∀ l, ‖z l‖ = 1) → ‖eval z (P u)‖ ≤ Real.exp (A*M))
      (_ : ∀ u z, (∀ l, ‖z l‖ = 1) → ‖eval z (Z u)‖ ≤ L*m j)
      (J : ℕ) (_ : J ≤ jetOrder (m j))
      (S : Finset (Fin n → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
      (z : X → (Fin n → ℂ) → σ → ℂ) (f : Λ → X → (Fin n → ℂ) → ℂ)
      (bad : Finset X) (K : Λ → ℝ)
      (_ : ∀ u x, x ∉ bad → ∀ y, (∀ l, ‖y l‖ = 1) →
        (∀ l, ‖z x y l‖ ≤ W) ∧ ‖eval (z x y) (P u) - f u x y‖ ≤ K u * (1/2:ℝ)^M ∧
        8 * ‖eval (z x y) (Z u)‖ ≤ (M : ℝ) ∧
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K u * Real.exp ‖eval (z x y) (Z u)‖ + 2 * ‖f u x y‖) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2))
      (a : X → MvPolynomial σ F → (Fin n → ℕ) → F) (b : Λ → X → (Fin n → ℕ) → ℂ)
      (_ : ∀ x ∉ bad, ∀ q y, (∀ l, ‖y l‖ = 1) →
        HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, y l ^ k l)
          (eval (z x y) (MvPolynomial.map ρ q)))
      (_ : ∀ u x, x ∉ bad → ∀ y, (∀ l, ‖y l‖ = 1) →
        HasSum (fun k => b u x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, y l ^ k l)
          (f u x y * Complex.exp (eval (z x y) (Z u)))),
      ∃ q : Λ → MvPolynomial σ F, ∀ u, ((q u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
        (∀ e, ∃ l t : ℤ, (2 : F) ^ bits * (q u).coeff e = (l : F) + (t : F) * i) ∧
        (∀ τ : F →+* ℂ, Real.log (1 + ∑ e ∈ (q u).support, ‖τ ((q u).coeff e)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
        ∀ x ∉ bad,
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (fun k => ρ (a x (q u) k))) -
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (b u x))‖ ≤ (1/2 : ℝ)^⌈(m j:ℝ)*R^T⌉₊ := by
  filter_upwards [interior_rate h v d n hd T ht,
    h.m_top.eventually (roundScale C (Fintype.card σ) w d hA hL),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hj hc hr
  intro R M D bits r W
  obtain ⟨hD,hbits,hlog⟩ := hc
  refine ⟨hbits,?_⟩
  intro F _ ρ i hi Λ X P Z hdeg hp hz J hJ S hs z f bad K hg a b ha hb
  have hr1 : 1 ≤ R := hr
  have hr0 : 0 < r := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le hr1) _)
  have hr' : r ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hr1) |>.trans (by simp)
  obtain ⟨q,hq⟩ := interior ρ i hi P Z M bits D J hdeg (Real.exp_pos _).le
    (show 1 ≤ W from one_le_pow₀ hr1) hp hz S hs hr0 hr'
    (show 0 ≤ (1/2:ℝ)^(M/2) by positivity) z f bad K hg a b ha hb
  refine ⟨q,fun u => ?_⟩
  obtain ⟨hu,hdn,hm,he⟩ := hq u
  exact ⟨(Nat.cast_le.mpr hu).trans hD, hdn,fun τ => hlog _ (by positivity) (hm τ),
    fun x hx => (he x hx).trans (hj J hJ S hs)⟩

end Q484.ChartFull


