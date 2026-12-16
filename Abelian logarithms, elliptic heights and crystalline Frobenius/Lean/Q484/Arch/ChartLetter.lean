import Q484.Arch.ChartPolynomial
import Q484.Arch.ShiftedJet

namespace Q484.Arch
open MvPolynomial

/-- One arithmetic approximant for the entire letter, including its denominator,
all embeddings, the exceptional rank, and the approximation in the marked embedding. -/
theorem chart_letter {σ F X Y : Type*} [Fintype σ] [Field F] [Fintype X] [Fintype Y]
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
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → F) (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z))) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∃ L E : Matrix Y Y ℂ, (shiftedJet S e p (fun x => a x q)).map ρ =
        shiftedJet S e p b + L + E ∧ L.rank ≤ bad.card * S.card ∧
        (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by
  obtain ⟨q, hq, hden, hmass, herr⟩ :=
    chart_polynomial ρ i hi P Z M bits D hd hB hW hP hZ
  refine ⟨q, hq, hden, hmass, ?_⟩
  apply shiftedJet_decomposition S hj e p bad ρ (fun x => a x q) b
    (fun x v => eval (z x v) (MvPolynomial.map ρ q) - f x v * Complex.exp (eval (z x v) Z))
    hr hr' hε hp
  · intro x hx v hv
    simpa only [sub_mul] using (ha x hx q v hv).sub (hb x hx v hv)
  · intro x hx v hv
    obtain ⟨hw, hh, hu, hz, he, hbudget⟩ := good x hx v hv
    exact (herr _ _ _ _ η K hw hη hh hu hz he).trans hbudget

end Q484.Arch
