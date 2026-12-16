import Q484.Smooth.GlobalDirectionOption
import Q484.Smooth.GlobalResidueIdeal
import Q484.Smooth.GlobalIdealPhase
import Q484.Smooth.GlobalCouplingSum

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Upper Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000

variable {β σ K G : Type} [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {d N k : ℕ} [NeZero N]


theorem globalCoupling_ideal (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (E : Matrix ↥(allSelections (Fin k) (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (M : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (q : Fin k × β → G → Fin d → ZMod N)
    (l : ↥(allSelections (Fin k) (β × Fin d)) → ZMod N) (f : Fin k × β → JetIndex d J × G)
    (x : Fin k × β → Fin d → ℕ)
    (hy : ∀ r j, q r (f r).2 j = (x r j : ZMod N))
    (hx : ∀ r, simplexNode (M r) (q r (f r).2) (f r).1 =
      M r *ᵥ (fun j => (x r j : ℂ))) (s : ℤ)
    (u : ℂ × (σ → ℂ))
    (hu : u = (s : ℂ) • ∑ a : Fin k → Option (β × Fin d),
      (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ℂ))) •
      (-(2 * (Real.pi : ℂ) * Complex.I * (l (optionSelection a)).val / N),
        -globalDirectionOption M E a)) :
    globalJetIdeal τ full m L J (((-s : ℤ) : ℂ) • E) (ζ ^ (-s)) M q l f =
      phaseAction full m L u := by
  have hv' : ∀ c j, τ (((-s : ℤ) : K) * v c j) = (((-s : ℤ) : ℂ) • E) c j :=
    fun c j => by rw [map_mul, map_intCast, hv, Matrix.smul_apply, smul_eq_mul]
  refine globalJetIdeal_phase τ full m L J _ _ hv' _ M q l f u ?_ ?_
  · rw [globalResidueIdeal τ ζ hζ s l x _ hy, hu]
    simp only [Prod.smul_fst, Prod.fst_sum, smul_eq_mul]
  · have hz : globalDirection τ (fun c j => ((-s : ℤ) : K) * v c j)
          (fun r => M r *ᵥ (fun j => (x r j : ℂ))) =
        ((-s : ℤ) : ℂ) • globalDirection τ v (fun r => M r *ᵥ (fun j => (x r j : ℂ))) := by
      ext j
      simp only [globalDirection, Finset.sum_apply, Pi.smul_apply, map_mul, map_intCast,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
    simp only [hx]
    rw [hz, globalDirection_option M E τ v hv (fun r j => (x r j : ℂ))]
    simp only [hu,
      Prod.smul_snd, Prod.snd_sum, smul_neg, Finset.sum_neg_distrib, Int.cast_neg, neg_smul]

end Q484.Smooth


