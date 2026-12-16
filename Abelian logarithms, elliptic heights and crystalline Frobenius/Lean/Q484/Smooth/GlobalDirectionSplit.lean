import Q484.Smooth.GlobalSymbol
import Q484.Smooth.GlobalFull
import Q484.Corners.Coordinate

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] {d : ℕ}

theorem globalDirection_split (τ : K →+* ℂ) (v : ↥(allSelections α (β × Fin d)) → (↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ (α → β)) → K)
    (h : (α → Fin d) → ℂ) (s : ℂ)
    (hv : ∀ c j, τ (v c j) =
      (s • expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (z : α × β → Fin d → ℂ) :
    globalDirection τ v z =
      s • physicalVector (fun i : α × (β × Fin d) => z (i.1,i.2.1) i.2.2) h := by
  refine Eq.trans ?_ (congrArg (fun u => s • u)
    (physical_coordinates (fun i : α × (β × Fin d) => z (i.1,i.2.1) i.2.2) h))
  funext j
  simp only [globalDirection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    phaseCoordinates, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hv c j, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

theorem globalDirection_proper (τ : K →+* ℂ) (v : ↥(allSelections α (β × Fin d)) → (↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ (α → β)) → K)
    (h : (α → Fin d) → ℂ) (s : ℂ)
    (hv : ∀ c j, τ (v c j) =
      (s • expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (z : α × β → Fin d → ℂ) (p : ↥((fullSelectionIndices α (β × Fin d))ᶜ)) :
    globalDirection τ v z (Sum.inl p) =
      s * ∏ i ∈ p.val.val, z (i.1,i.2.1) i.2.2 := by
  exact congrFun (globalDirection_split τ v h s hv z) (Sum.inl p)

theorem globalDirection_full (τ : K →+* ℂ) (v : ↥(allSelections α (β × Fin d)) → (↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ (α → β)) → K)
    (h : (α → Fin d) → ℂ) (s : ℂ)
    (hv : ∀ c j, τ (v c j) =
      (s • expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (z : α × β → Fin d → ℂ) (f : α → β) :
    globalDirection τ v z (Sum.inr f) =
      s * ∑ g : α → Fin d, (∏ a, z (a,f a) (g a)) * h g := by
  exact congrFun (globalDirection_split τ v h s hv z) (Sum.inr f)

theorem globalDirection_full_transform (τ : K →+* ℂ) (v : ↥(allSelections α (β × Fin d)) → (↥((fullSelectionIndices α (β × Fin d))ᶜ) ⊕ (α → β)) → K)
    (h : (α → Fin d) → ℂ) (s : ℂ)
    (hv : ∀ c j, τ (v c j) =
      (s • expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (M : α → Matrix (Fin d) (Fin d) ℂ)
    (z : α × β → Fin d → ℂ) (f : α → β) :
    globalDirection τ v (fun r => M r.1 *ᵥ z r) (Sum.inr f) =
      s * ∑ g : α → Fin d, (∏ a, z (a,f a) (g a)) * globalFullTransform M h g := by
  rw [globalDirection_full τ v h s hv]
  congr 1
  have hp (k : α → Fin d) :
      (∏ a, (M a *ᵥ z (a,f a)) (k a)) =
        ∑ g : α → Fin d, (∏ a, M a (k a) (g a)) * ∏ a, z (a,f a) (g a) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.prod_sum (fun a j => M a (k a) j * z (a,f a) j)]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  simp only [hp, globalFullTransform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

end Q484.Smooth

