import Q484.Smooth.PhysicalPhase

namespace Q484.Smooth

variable {k : ℕ} {W κ V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V]
    (v : W → (Fin k → κ) → V) (b : W → Fin k → κ → ℂ) (p : Fin k → κ)

noncomputable def coordinateProjection (W : Type*) (_ : W) (a : Fin k → κ)
    (j : Fin k) : (κ → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (a j)

noncomputable def coordinatePhase :=
  physicalCoefficient (coordinateProjection W) v b (fun _ j => Pi.single (p j) 1)

theorem coordinatePhase_full (z : V) (hz : ∀ w, v w p = z) :
    coordinatePhase v b p ⟨Finset.univ, Finset.mem_univ _⟩ = fun _ => z := by
  unfold coordinatePhase
  apply physicalCoefficient_active _ _ _ _ {p}
  · intro w a ha
    have hp : a ≠ p := by simpa only [Finset.mem_singleton] using ha
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
    refine ⟨j,?_⟩
    change (Pi.single (p j) (1 : ℂ) : κ → ℂ) (a j) = 0
    exact Pi.single_eq_of_ne hj _
  · intro w
    simp [coordinateProjection,hz]

theorem coordinatePhase_sum (x : Fin k → ℂ) :
    (∑ c : ↥(Finset.univ : Finset (Finset (Fin k))),
      (∏ j ∈ c.val, x j) • coordinatePhase v b p c) =
      fun w => ∑ a, (∏ j, ((if a j = p j then x j else 0) + b w j (a j))) • v w a := by
  unfold coordinatePhase
  rw [physicalCoefficient_sum]
  funext w
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : a j = p j
  · simp [coordinateProjection,h]
  · simp [coordinateProjection,h,Pi.single_eq_of_ne h]

end Q484.Smooth
