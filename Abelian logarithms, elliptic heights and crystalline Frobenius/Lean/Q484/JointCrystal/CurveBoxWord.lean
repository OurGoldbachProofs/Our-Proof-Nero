import Q484.JointCrystal.CurveBoxDifferential

namespace Q484.JointCrystal
open Q484.FourierCut MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

variable {σ K : Type} [Field K] {d : ℕ}

theorem curveBoxDerivativeWord (D : Fin d → σ → MvPolynomial σ K) (p : MvPolynomial σ K)
    (w : List (Fin d)) :
    ∃ q : MvPolynomial σ K, ∀ (τ : K →+* ℂ) (z : (Fin d → ℂ) → σ → ℂ)
      (x : Fin d → ℂ) (v : Fin d → Fin d → ℂ),
      (∀ᶠ y in 𝓝 x, (∀ j, DifferentiableAt ℂ (fun u => z u j) y) ∧
       (∀ i j, fderiv ℂ (fun u => z u j) y (v i) = conjugatePolynomial τ (D i j) z y)) →
      holoWordDeriv v w (conjugatePolynomial τ p z) =ᶠ[𝓝 x] conjugatePolynomial τ q z := by
  induction w with
  | nil => exact ⟨p, fun _ _ _ _ _ => EventuallyEq.rfl⟩
  | cons i w ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨q,hq⟩ := curveBoxDifferential (d := d) (D i) r
    refine ⟨q, fun τ z x v he => ?_⟩
    filter_upwards [eventually_eventually_nhds.mpr (hr τ z x v he), he] with y hy hd
    have hy' : holoWordDeriv v w (conjugatePolynomial τ p z) =ᶠ[𝓝 y]
        conjugatePolynomial τ r z := hy
    rw [holoWordDeriv, hy'.fderiv_eq]
    exact (hq τ z y (v i) hd.1 (hd.2 i)).2

theorem curveBoxTaylor (D : Fin d → σ → MvPolynomial σ K) (p : MvPolynomial σ K) :
    ∃ coeff : (σ → K) → (Fin d → ℕ) → K, ∀ (τ : K →+* ℂ) (z : (Fin d → ℂ) → σ → ℂ)
      (x : Fin d → ℂ) (v : Fin d → Fin d → ℂ) (a : σ → K),
      (∀ j, τ (a j) = z x j) →
      (∀ᶠ y in 𝓝 x, (∀ j, DifferentiableAt ℂ (fun u => z u j) y) ∧
       (∀ i j, fderiv ℂ (fun u => z u j) y (v i) = conjugatePolynomial τ (D i j) z y)) →
      ∀ m : Fin d → ℕ, τ (coeff a m) =
        holoMultiDeriv v m (conjugatePolynomial τ p z) x / ∏ j, ((m j).factorial : ℂ) := by
  choose q hq using fun m : Fin d → ℕ =>
    curveBoxDerivativeWord D p ((List.ofFn fun i : Fin d => List.replicate (m i) i).flatten)
  refine ⟨fun a m => eval a (q m) / ∏ j, ((m j).factorial : K), ?_⟩
  intro τ z x v a ha he m
  rw [holoMultiDeriv, (hq m τ z x v he).eq_of_nhds, map_div₀, map_prod]
  simp only [map_natCast]
  congr 1
  unfold conjugatePolynomial
  generalize q m = r
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p s hp hs => simp only [map_add, hp, hs]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.map_X, eval_X, hp, ha]

end
end Q484.JointCrystal

