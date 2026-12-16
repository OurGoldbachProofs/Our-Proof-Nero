import Q484.Quant.SmallInput
import Q484.Tensor.Station

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Tensor MvPolynomial Asymptotics

variable {K : Type} [NormedField K] [IsUltrametricDist K]

private theorem jetWordPair {W : Type} {a b : W → K} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ w, localPair 1 δ (a w) (b w)) (l : List W) :
    localPair 1 δ (l.map a).prod (l.map b).prod := by
  induction l with
  | nil => simp [localPair, hd]
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons]
    have mulBound {s t : K} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖s*t‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans hs
    refine ⟨mulBound (h w).1 ih.1, mulBound (h w).2.1 ih.2.1, ?_⟩
    rw [show a w * (l.map a).prod - b w * (l.map b).prod =
      (a w - b w) * (l.map a).prod + b w * ((l.map a).prod - (l.map b).prod) by ring]
    have ultra (s t : K) : ‖s+t‖ ≤ max ‖s‖ ‖t‖ := by
      simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (s+t) t 0
    refine (ultra _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih.1).trans (h w).2.2
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h w).2.1).trans ih.2.2

noncomputable def jetLetter {W T : Type} (s : Finset T) (c : T → K)
    (words : T → List W) (a : W → K) : K :=
  ∑ t ∈ s, c t * ((words t).map a).prod

theorem jetLetterPair {W T : Type} {a b : W → K} {δ H : ℝ} (hd : 0 ≤ δ)
    (hH : 0 ≤ H) (h : ∀ w, localPair 1 δ (a w) (b w))
    (s : Finset T) (c : T → K) (words : T → List W) (hc : ∀ t ∈ s, ‖c t‖ ≤ H) :
    localPair H (H * δ) (jetLetter s c words a) (jetLetter s c words b) := by
  have ultra (u v : K) : ‖u+v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (u+v) v 0
  have hs := stationSum ultra s c (fun t => ((words t).map a).prod)
    (fun t => MvPolynomial.C (((words t).map b).prod)) 0 (fun _ : Unit => (0:K))
    (D := 1) hH hd hc (by simpa using hH)
    (fun t _ => by simpa only [eval_C] using jetWordPair hd h (words t))
  simpa [jetLetter] using hs

variable {ι : Type} [Fintype ι] [DecidableEq ι] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

/-- The two local letter bounds of fixedLettersExcluded, uniformly over matrix
sizes, word lengths, and finite coefficient supports at each level. -/
theorem QuantitativeInput.receiving_letters (x : QuantitativeInput r u E z)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (hg : (fun n => Real.log (P n)) =O[atTop]
      (fun n => Real.log (coeffHeight (x.f n)) ^
        (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) ^ (u - 1) *
          ((u - 1).factorial : ℝ)))) :
    ∀ᶠ n in atTop,
    ∀ (F L V X Ξ T : Type) [Field F] [NormedField L]
      (embed : F →+* L) (lift : L →+* K) (_ : ∀ y, ‖lift y‖ = ‖y‖)
      (point : V → L) (letters : Ξ → Matrix X X F)
      (repl : Ξ → Matrix X X (MvPolynomial V F))
      (s : Finset T) (c : Ξ → X → X → T → K)
      (words : Ξ → X → X → T → List (Fin (Fintype.card ι * r) → Letter ι))
      (cost scale : ℝ),
      cost ≤ 30 * (P n - scale) →
      (∀ l i j t, t ∈ s → ‖c l i j t‖ ≤ (2:ℝ)^cost) →
      (∀ l i j, lift (embed (letters l i j)) =
        jetLetter s (c l i j) (words l i j) (pureCoordinates _ (jetDirection ι K))) →
      (∀ l i j, lift (eval point (MvPolynomial.map embed (repl l i j))) =
        jetLetter s (c l i j) (words l i j) (fun w =>
          aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
            (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) →
      (∀ l i j, ‖embed (letters l i j)‖ ≤ (2:ℝ)^cost) ∧
      (∀ l i j, ‖embed (letters l i j) - eval point (MvPolynomial.map embed (repl l i j))‖ ≤
        (2:ℝ)^(-30 * scale)) := by
  filter_upwards [x.jets P hP hg] with n hn
  intro F L V X Ξ T _ _ embed lift hiso point letters repl s c words cost scale slack hc ho hr
  have pair := fun l i j => jetLetterPair (H := (2:ℝ)^cost) (δ := (2:ℝ)^(-30 * P n)) (by positivity) (by positivity) hn s
    (c l i j) (words l i j) (hc l i j)
  constructor
  · intro l i j
    rw [← hiso, ho]
    exact (pair l i j).1
  · intro l i j
    rw [← hiso, map_sub, ho, hr]
    refine (pair l i j).2.2.trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Quant

