import Q484.Readout.ChartLetterCost

namespace Q484.Readout
open Q484.Smooth MvPolynomial
open scoped NumberField

/-- Select once, at the marked embedding. All conjugate bounds below
are size bounds. Other phase approximations require a decomposition
for these same chosen letters, as in phaseWord. -/
theorem chartFamily {F σ Y S T : Type*} [Field F] [NumberField F]
    [Fintype Y] [DecidableEq Y] (ρ : F →+* ℂ)
    (jet : S → MvPolynomial σ F → Matrix Y Y F)
    (P : S → Matrix Y Y ℂ) (I : Ideal (𝓞 F)) (D d : ℕ)
    (cost : S → ℕ) (w : T → ℤ → List S) (hw : ∀ t u, (w t u).length ≤ d)
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hp : ∀ l y x, ‖P l y x‖ ≤ A)
    (pick : ∀ l, ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      ∃ U : Matrix Y Y F, U = jet l q ∧
      (∀ y x, IdealClears I (U y x)) ∧
      (∀ (τ : F →+* ℂ) y x, ‖τ (U y x)‖ ≤ B) ∧
      ∃ L E : Matrix Y Y ℂ, U.map ρ = P l + L + E ∧
        L.rank ≤ cost l ∧ (∀ y x, ‖E y x‖ ≤ δ) ∧
        ∀ y x, ‖P l y x + E y x‖ ≤ A + δ) :
    ∃ q : S → MvPolynomial σ F, (∀ l, (q l).totalDegree ≤ D) ∧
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
  choose q hq Z hz hd hm L E hs hr he hb using pick
  have hpa : ∀ l y x, ‖P l y x‖ ≤ A + δ :=
    fun l y x => (hp l y x).trans (le_add_of_nonneg_right hδ)
  choose M hM err using fun t u =>
    wordSplit ρ Z P L E (w t u) (A+δ) δ (hA.trans (le_add_of_nonneg_right hδ))
      hδ hs hpa hb he
  refine ⟨q,hq,Z,hz,hd,fun τ l => hm l τ,fun t u => wordDen Z hd _ (hw t u),
    fun τ t u => wordSize Z τ hB (fun l => hm l τ) _ (hw t u),M,?_,?_⟩
  · intro t u
    apply (hM t u).trans
    generalize w t u = v
    induction v with
    | nil => exact le_rfl
    | cons l v ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hr l) ih
  · intro t u y x
    rw [norm_sub_rev]
    exact err t u y x

end Q484.Readout
