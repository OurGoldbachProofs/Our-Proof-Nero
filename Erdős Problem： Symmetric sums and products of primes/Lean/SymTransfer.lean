import SymTransferAE
import SymTransferOrbit
import SymTransferLarge
import SymTransferMeas
open MeasureTheory Filter SymTransfer
open scoped Classical ENNReal
namespace SymPrime
set_option maxHeartbeats 1400000 in
theorem transfer {μ : Measure Ω} [IsProbabilityMeasure μ] (he : Ergodic (shift 1) μ)
    (pres : ∀ n, MeasurePreserving (shift n) μ μ)
    (mon : ∀ᵐ ω ∂μ, Monotone ω ∧ ω 0 = 0) {a : ℝ}
    (sub : ∀ᵐ ω ∂μ, ∀ ε:ℝ,0<ε→∀ᶠ n:ℤ in cofinite, |ω n - a*n| ≤ ε*|(n:ℝ)|)
    {R : Set ℕ} (hr : Bohr R) {σ B : ℝ} (hs : σ=1 ∨ σ=-1)
    (pos : 0 < μ.real {ω|bad R σ B ω}) :
    ∃ f:Ω→ℝ, Measurable f ∧ ∀ᵐ ω ∂μ, ∀ n:ℤ, σ*(ω n - a * (n:ℝ)) = f (shift n ω) - f ω := by
  obtain ⟨m,N,G,hG,sm,good,mark⟩ := large shift pres σ (ae_large he mon hr hs pos)
  have posG : 0 < μ.real G := by
    rw [probReal_compl_eq_one_sub hG] at sm
    linarith
  refine transfer_meas (μ := μ) (F := fun ω n => σ*(ω n - a * (n:ℝ)))
    (T := shift) (fun n => by fun_prop) (fun n => (pres n).measurable) hG ?_ ?_ ?_ ?_
  · filter_upwards [mon] with x hx n j
    simp only [shift,hx.2,Int.cast_add,add_comm n j]
    ring
  · filter_upwards with x n j
    funext i
    simp only [shift,zero_add,add_assoc,add_comm n j]
    ring
  · filter_upwards [visits he hG posG] with x hx
    obtain ⟨j,_,hj⟩ := (hx 0).1
    exact ⟨_,j,hj,rfl⟩
  · filter_upwards [sub,mon,mark,frequency he hG sm] with x hsub hx hm hf
    apply SymTransfer.orbit (σ := σ) (a := a) (M := m) (G := G) hx.2 _ _ hf ⟨N,good⟩
    · intro ε he
      rcases hs with rfl|rfl <;> simpa only [abs_mul, abs_neg, abs_one, one_mul] using hsub ε he
    · simpa only [marked,Set.mem_ofPred_eq,Set.mem_inter_iff,Int.natAbs_neg,Int.natAbs_natCast,
        and_left_comm,and_assoc,and_comm] using hm
#print axioms transfer
end SymPrime
