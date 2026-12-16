import Q484.Compression.SelectionBound

noncomputable section
namespace Q484.Corners

variable {Ξ W κ : Type} {k N : ℕ}
    (Δ : Ξ → Finset (Fin k) → (Fin k → Fin N) → W → Fin k → κ → ℤ)

/-- Product of the local register coordinates after applying the shift mask. -/
def maskedWeight (ξ : Ξ) (s : Finset (Fin k)) (i : Fin k → Fin N)
    (w : W) (a : Fin k → κ) : ℤ :=
  ∏ t, Δ ξ s i w t (a t)

theorem maskedWeight_bound [Fintype κ] (ξ : Ξ) (U : Fin k → ℕ)
    (h : ∀ s i w t b, (Δ ξ s i w t b).natAbs ≤ U t) :
    ∀ s i w a, (maskedWeight Δ ξ s i w a).natAbs ≤ ∏ t, U t := by
  intro s i w a
  exact Q484.Compression.selection_frequency_bound
    (fun p : Fin k × Unit × κ => Δ ξ s i w p.1 p.2.2)
    (fun _ => ()) a U (fun t _ b => h s i w t b)

theorem maskedWeight_uniform [Fintype κ] (B : ℕ)
    (h : ∀ ξ s i w t b, (Δ ξ s i w t b).natAbs ≤ B) :
    ∀ ξ s i w a, (maskedWeight Δ ξ s i w a).natAbs ≤ B ^ k := by
  intro ξ s i w a
  simpa using maskedWeight_bound Δ ξ (fun _ => B) (h ξ) s i w a

/-- Expand the local phase on coordinate tensors. The target may be the
whole function of labels with values in scalar and Taylor coefficients. -/
theorem maskedWeight_phase [Fintype κ] [DecidableEq κ]
    {E : Type} [AddCommMonoid E] [Module ℂ E]
    (P : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => κ → ℂ) E)
    (ξ : Ξ) (s : Finset (Fin k)) (i : Fin k → Fin N) (w : W) :
    P (fun t b => (Δ ξ s i w t b : ℂ)) =
      ∑ a : Fin k → κ, (maskedWeight Δ ξ s i w a : ℂ) •
        P (fun t => Pi.single (a t) 1) := by
  have h (t : Fin k) :
      ∑ b : κ, (Δ ξ s i w t b : ℂ) • (Pi.single b 1 : κ → ℂ) =
        fun b => (Δ ξ s i w t b : ℂ) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have hs := P.map_sum (fun t b =>
    (Δ ξ s i w t b : ℂ) • (Pi.single b 1 : κ → ℂ))
  simp only [h] at hs
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro a _
  simpa only [maskedWeight, Int.cast_prod, RingHom.id_apply] using!
    P.map_smul_univ (fun t => (Δ ξ s i w t (a t) : ℂ))
      (fun t => Pi.single (a t) 1)

end Q484.Corners
