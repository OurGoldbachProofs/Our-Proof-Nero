import Q484.Mixed.AnalyticDisk

namespace Q484.Mixed

open NormedSpace

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    (D : AddSubgroup F) (hD : ∀ x : D, ‖(x : F)‖ₑ < (expSeries F F).radius)

include hD in
theorem analytic_receiving_relabel (d : D) (N : ℕ) (b : Fˣ)
    (hb : (b : F) ^ N = exp (N • (d : F))) :
    ∃ δ : Fˣ, δ ^ N = 1 ∧ ∀ (j : ℤ) (ζ : Fˣ),
      (ζ ^ N = 1 → (ζ * δ ^ j) ^ N = 1) ∧
      (ζ : F) * (b : F) ^ j = ((ζ * δ ^ j : Fˣ) : F) * exp (j • (d : F)) := by
  have hb' : b ^ N = (analyticDiskExp D hD (N • d)).toMul := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hb
  obtain ⟨δ, ht, h⟩ := receiving_relabel (analyticDiskExp D hD) d N
    (α := (analyticDiskExp D hD (N • d)).toMul) rfl hb'
  refine ⟨δ, ht, ?_⟩
  intro j ζ
  refine ⟨fun hz => (h j ζ hz).1, ?_⟩
  have he := (h j 1 (one_pow N)).2
  rw [one_mul, one_mul] at he
  have he' : (b : F) ^ j = ((δ ^ j : Fˣ) : F) * exp (j • (d : F)) := by
    rw [← Units.val_zpow_eq_zpow_val]
    exact congrArg (fun u : Fˣ => (u : F)) he
  rw [he', Units.val_mul, mul_assoc]

end Q484.Mixed
