import Q484.FourierCut.Polynomial

namespace Q484.JointCrystal
open Q484.FourierCut MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

variable {σ K : Type} [Field K] {d : ℕ}

theorem curveBoxDifferential (D : σ → MvPolynomial σ K) (p : MvPolynomial σ K) :
    ∃ q : MvPolynomial σ K, ∀ (τ : K →+* ℂ) (z : (Fin d → ℂ) → σ → ℂ)
      (x v : Fin d → ℂ),
      (∀ j, DifferentiableAt ℂ (fun y => z y j) x) →
      (∀ j, fderiv ℂ (fun y => z y j) x v = conjugatePolynomial τ (D j) z x) →
      DifferentiableAt ℂ (conjugatePolynomial τ p z) x ∧
      fderiv ℂ (conjugatePolynomial τ p z) x v = conjugatePolynomial τ q z x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun τ z x v _ _ => ?_⟩
    have h : conjugatePolynomial τ (C a) z = fun _ => τ a := by
      funext y
      simp [conjugatePolynomial]
    rw [h]
    exact ⟨differentiableAt_const _, by simp [conjugatePolynomial]⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q+s, fun τ z x v hd he => ?_⟩
    obtain ⟨ha,hb⟩ := hq τ z x v hd he
    obtain ⟨hc,hf⟩ := hs τ z x v hd he
    have hh : conjugatePolynomial τ (p+r) z =
        conjugatePolynomial τ p z + conjugatePolynomial τ r z := by
      ext y
      simp [conjugatePolynomial]
    rw [hh, fderiv_add ha hc]
    exact ⟨ha.add hc, by simp [hb, hf, show conjugatePolynomial τ (q+s) z x =
      conjugatePolynomial τ q z x + conjugatePolynomial τ s z x by simp [conjugatePolynomial]]⟩
  | mul_X p j hp =>
    obtain ⟨q,hq⟩ := hp
    refine ⟨p * D j + X j * q, fun τ z x v hd he => ?_⟩
    obtain ⟨ha,hb⟩ := hq τ z x v hd he
    have hh : conjugatePolynomial τ (p * X j) z =
        conjugatePolynomial τ p z * (fun y => z y j) := by
      funext y
      simp [conjugatePolynomial]
    rw [hh, fderiv_mul ha (hd j)]
    refine ⟨ha.mul (hd j), ?_⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hb, he]
    simp [conjugatePolynomial, add_comm, mul_comm]

end
end Q484.JointCrystal
