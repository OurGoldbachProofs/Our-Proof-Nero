import Q484.Smooth.GlobalCouplingIdeal

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Upper Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000

variable {β σ K G : Type} [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {d N k : ℕ} [NeZero N]


theorem globalCoupling_grid {W Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : ℕ} (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (E : Matrix ↥(allSelections (Fin k) (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (M : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (q : Fin k × β → G → Fin d → ZMod N)
    (l : ↥(allSelections (Fin k) (β × Fin d)) → ZMod N) (f : Fin k × β → JetIndex d J × G)
    (x : Fin k × β → Fin d → ℕ)
    (hy : ∀ r j, q r (f r).2 j = (x r j : ZMod N))
    (hx : ∀ r, simplexNode (M r) (q r (f r).2) (f r).1 =
      M r *ᵥ (fun j => (x r j : ℂ)))
    (key : Fin n ↪ (Fin k → Option (β × Fin d)))
    (v₀ : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → Option (β × Fin d)) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → Fin k → Option (β × Fin d) → ℂ)
    (p : Fin n) (s : Finset (Fin k)) (L₀ : ↥full → Λ) (w : W) (i : Fin k → Fin N)
    (hz : ∀ t a, (if a = key p t then ((i t).val : ℂ) else 0) + b w t a =
      a.elim 1 (fun u => (x (t,u.1) u.2 : ℂ)))
    (hc : ∀ a, gridCoefficient full key v₀ H rest w a L₀ =
      (-(2 * (Real.pi : ℂ) * Complex.I * (l (optionSelection a)).val / N),
        -globalDirectionOption M E a)) :
    let sign := (-1 : ℤ)^(k-s.card)
    globalJetIdeal τ full m L J (((-sign : ℤ) : ℂ) • E) (ζ ^ (-sign)) M q l f =
      phaseAction full m L (couplingPhase Finset.univ
        (coordinatePhase (gridCoefficient full key v₀ H rest) b (key p)) s (L₀,w,i)) := by
  intro sign
  apply globalCoupling_ideal τ full m L J v E hv ζ hζ M q l f x hy hx sign
  rw [globalCoupling_sum full key v₀ H rest b p s L₀ w i _ hz _ hc]
  simp only [sign, Int.cast_pow, Int.cast_neg, Int.cast_one]

end Q484.Smooth
