import Q484.Readout.ChartFamily

namespace Q484.Readout
open Q484.Smooth MvPolynomial
open scoped NumberField

theorem chartFamily_dyadic {F σ Y S T : Type*} [Field F] [NumberField F]
    [Fintype Y] [DecidableEq Y] (ρ : F →+* ℂ) (i : F) (bits : ℕ)
    (jet : S → MvPolynomial σ F → Matrix Y Y F)
    (P : S → Matrix Y Y ℂ) (I : Ideal (𝓞 F)) (D d : ℕ)
    (cost : S → ℕ) (w : T → ℤ → List S) (hw : ∀ t u, (w t u).length ≤ d)
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hp : ∀ l y x, ‖P l y x‖ ≤ A)
    (pick : ∀ l, ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ a b : ℤ, (2 : F)^bits * q.coeff j = (a : F) + (b : F) * i) ∧
      ∃ U : Matrix Y Y F, U = jet l q ∧
      (∀ y x, IdealClears I (U y x)) ∧
      (∀ (τ : F →+* ℂ) y x, ‖τ (U y x)‖ ≤ B) ∧
      ∃ L E : Matrix Y Y ℂ, U.map ρ = P l + L + E ∧
        L.rank ≤ cost l ∧ (∀ y x, ‖E y x‖ ≤ δ) ∧
        ∀ y x, ‖P l y x + E y x‖ ≤ A + δ) :
    ∃ q : S → MvPolynomial σ F, (∀ l, (q l).totalDegree ≤ D) ∧
    (∀ l j, ∃ a b : ℤ, (2 : F)^bits * (q l).coeff j = (a : F) + (b : F) * i) ∧
    ∃ Z : S → Matrix Y Y F, (∀ l, Z l = jet l (q l)) ∧
      (∀ l y x, IdealClears I (Z l y x)) ∧
      (∀ (τ : F →+* ℂ) l y x, ‖τ (Z l y x)‖ ≤ B) ∧
      (∀ t u y x, IdealClears (I^d) (((w t u).map Z).prod y x)) ∧
      (∀ (τ : F →+* ℂ) t u y x, ‖τ (((w t u).map Z).prod y x)‖ ≤
        ((Fintype.card Y : ℝ) * B + 1)^d) ∧
    ∃ M : T → ℤ → Matrix Y Y ℂ,
      (∀ t u, (M t u - ((w t u).map P).prod).rank ≤ ((w t u).map cost).sum) ∧
      ∀ t u y x, ‖M t u y x - ρ (((w t u).map Z).prod y x)‖ ≤
        (Fintype.card Y : ℝ)^(w t u).length * ((w t u).length + 1 : ℕ) *
          (A+δ)^(w t u).length * δ := by
  choose q hq hdy hrest using pick
  obtain ⟨_, _, Z, hz, hZ⟩ := chartFamily (σ := σ) ρ (fun l _ => jet l (q l)) P I D d cost w hw
    hA hB hδ hp (fun l => ⟨q l, hq l, hrest l⟩)
  exact ⟨q, hq, hdy, Z, hz, hZ⟩

end Q484.Readout
