import Q484.Mixed.Split

namespace Q484.Mixed

open NormedSpace

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    (D : AddSubgroup F) (hD : ∀ x : D, ‖(x : F)‖ₑ < (expSeries F F).radius)

omit [CharZero F] [CompleteSpace F] in
include hD in
theorem disk_mem_exp_ball (x : D) :
    (x : F) ∈ Metric.eball (0 : F) (expSeries F F).radius := by
  simpa only [Metric.mem_eball, edist_zero_right] using hD x

/-- Restriction of the analytic exponential to any additive subgroup
strictly inside its convergence disk, with values in the unit group. -/
noncomputable def analyticDiskExp : D →+ Additive Fˣ where
  toFun x := Additive.ofMul (isUnit_exp_of_mem_ball (disk_mem_exp_ball D hD x)).unit
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    exact exp_zero
  map_add' x y := by
    apply Additive.toMul.injective
    apply Units.ext
    exact exp_add_of_mem_ball (disk_mem_exp_ball D hD x) (disk_mem_exp_ball D hD y)

@[simp] theorem analyticDiskExp_val (x : D) :
    ((analyticDiskExp D hD x).toMul : F) = exp (x : F) := rfl

include hD in
theorem analytic_receiving_split (d : D) (N : ℕ) (j : ℤ)
    {α y : Fˣ} (hα : exp (N • (d : F)) = (α : F)) (hy : y ^ N = α ^ j) :
    ∃! ζ : Fˣ, ζ ^ N = 1 ∧ (y : F) = (ζ : F) * exp (j • (d : F)) := by
  have ha : (analyticDiskExp D hD (N • d)).toMul = α := by
    apply Units.ext
    exact hα
  have hs := receiving_split (analyticDiskExp D hD) d N j ha hy
  obtain ⟨ζ, ⟨ht, he⟩, hu⟩ := hs
  refine ⟨ζ, ⟨ht, ?_⟩, ?_⟩
  · exact congrArg (fun u : Fˣ => (u : F)) he
  · intro z hz
    apply hu
    refine ⟨hz.1, Units.ext ?_⟩
    exact hz.2

end Q484.Mixed
