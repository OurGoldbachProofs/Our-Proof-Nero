import Q484.Mixed.Nonzero

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Criterion Q484.Scales Q484.Stopping Filter Module MvPolynomial

theorem trace_obstruction {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Field K]
    {m : ℕ} (hm : 2 ≤ m) {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix I I ℂ}
    (hU : IsUnit U.det) (v : I → ℂ) (f : MvPolynomial I ℚ) (a : I → ℤ)
    (fp : K) (hz : fp = 0) (Φ : PowerSpace I m →L[ℂ] ℂ)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (r : ℕ) (read : ∀ z, Φ (sample m τ U z) = U.det ^ r * aeval z f) (D : ℕ)
    {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun n => stageSize d (level b d n) (j n)) atTop atTop)
    (h : ∀ᶠ n in atTop, SelectedAt m τ U v p b d n (j n) (q n)) :
    let F := fun n => stageSystem m τ U v d (level b d) (cutoff b) n (j n)
    let P := fun n => primeWindowSet (window b n (j n))
    let W := fun n => equationSpace ℂ (F n)
    ∀ᶠ n in atTop, (∀ z ∈ W n, ∀ x : I → ℂ, tensorShear m x z ∈ W n) →
      2 ≤ finrank ℂ (W n) ∧
      let M := sampledIndex (F n) (P n) (q n)
      ∀ (count : ℕ) (nodes : Fin count → I → ℂ) (c : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (M:ℝ)^D) → (∀ i, ‖c i‖ ≤ (M:ℝ)^D) →
      ¬ Nonempty (TraceData fp (W n) Φ c
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample m τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(M^4))⁻¹) := by
  cases m with
  | zero => omega
  | succ k =>
    intro F P W
    have hne : Φ (sample (k+1) τ U (fun i => (a i : ℂ))) ≠ 0 := by
      rw [read]
      exact mul_ne_zero (pow_ne_zero r hU.ne_zero) ha
    have hdim := hN.eventually (eventually_two_samples hτ hU v k
      (show (0 : I → ℂ) ≠ 1 from zero_ne_one))
    have hg := hN.eventually (eventually_grid τ U v f a fp Φ hne D)
    filter_upwards [h,hdim,hg] with n hn ht hgrid
    intro stable
    have inv : ∀ w : I → ℂ, ∀ x ∈ W n, tensorShear (k+1) w x ∈ W n :=
      fun w x hx => stable x hx w
    refine ⟨ht _ inv hn.close,?_⟩
    intro M count nodes c hnodes hc trace
    obtain ⟨_,_,_,hl,hu,_⟩ := hn.sampling
    obtain ⟨levelData⟩ := hgrid _ hl hu _ inv hn.close count nodes c hnodes hc trace.some
    exact grid_nonzero hτ ha read levelData hz

end Q484.Mixed
