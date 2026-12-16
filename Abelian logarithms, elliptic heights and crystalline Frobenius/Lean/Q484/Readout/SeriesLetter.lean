import Q484.Readout.ChartExpansion
import Q484.Readout.ChartLetterCost
import Q484.Readout.ChartSeries

namespace Q484.Readout
open Q484.Arch Q484.Smooth MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1600000 in
theorem seriesLetter {σ F X Y : Type} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z)))
    (T : X → Type) (τ : ∀ x, T x → F →+* ℂ) (w : ∀ x, T x → Fin d → ℂ)
    (ζ : ∀ x, T x → σ → ℂ) (rad : ∀ x, T x → ℂ)
    (hz : ∀ x j, HasChartSeries (τ x) (fun t l => rad x t * w x t l) (fun t => ζ x t j))
    (marked : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) → ∃ t : T x,
      τ x t = ρ ∧ w x t = v ∧ ζ x t = z x v ∧ rad x t = (r : ℂ)) :
    ∃ G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F,
      (∀ x (q : MvPolynomial σ F) (t : T x),
        HasSum (fun k => τ x t (∑ j ∈ q.support, q.coeff j * G x j k) *
          rad x t ^ (∑ l, k l) * ∏ l, w x t l ^ k l)
          (eval (ζ x t) (MvPolynomial.map (τ x t) q))) ∧
      ∀ (I : Ideal (𝓞 F)) (H : ℝ), 0 ≤ H →
      (∀ q : MvPolynomial σ F, q.totalDegree ≤ D → ∀ j ∈ q.support,
        ∀ x (k l : ↥S), l.val ≤ k.val → IdealClears I (G x j (k.val - l.val))) →
      (∀ q : MvPolynomial σ F, q.totalDegree ≤ D → ∀ (ψ : F →+* ℂ) j, j ∈ q.support →
        ∀ x (k l : ↥S), l.val ≤ k.val → ‖ψ (G x j (k.val - l.val))‖ ≤ H) →
      ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      ∃ U : Matrix Y Y F, U = shiftedJet S e p
        (fun x k => ∑ j ∈ q.support, q.coeff j * G x j k) ∧
      (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * I) (U y x)) ∧
      (∀ (ψ : F →+* ℂ) y x, ‖ψ (U y x)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * H) ∧
      ∃ L E : Matrix Y Y ℂ, U.map ρ = shiftedJet S e p b + L + E ∧
        L.rank ≤ bad.card * S.card ∧ (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by
  choose G hG using fun x => chartSeries_radius (τ x) (w x) (ζ x) (rad x) (hz x)
  refine ⟨G,hG,?_⟩
  intro I H hH den size
  refine chartLetterCost ρ i hi P Z M bits D J hd hB hW hP hZ S hj hη hr hr' hε
    z f h u e p bad good (fun x q k => ∑ j ∈ q.support, q.coeff j * G x j k)
    b hp ?_ hb (fun j => shiftedJet S e p (fun x => G x j)) I hH
    (fun q _ => chartExpansion S e p G q)
    (fun q hq j hj' => chartExpansion_den S e p G I j (den q hq j hj'))
    (fun q hq ψ j hj' => chartExpansion_bound S e p G ψ j hH (size q hq ψ j hj'))
  intro x hx q v hv
  obtain ⟨t,ht,hw,hz',hr''⟩ := marked x hx v hv
  simpa only [ht,hw,hz',hr''] using hG x q t

end Q484.Readout

