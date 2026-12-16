import Q484.Mixed.DivisionDisk
import Q484.Mixed.AnalyticDisk

namespace Q484.Mixed

open NormedSpace

theorem torus_rows {F T : Type} [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] [IsUltrametricDist F] {p : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : F)‖ < 1) (v : T → F)
    (hv : ∀ i, ‖v i‖ₑ < (expSeries F F).radius) (N : ℕ) (hn : ¬ p ∣ N) :
    ∃ d : Additive (T → Fˣ), ∀ (j : ℕ) (i : T),
      (((j • d).toMul i) : F) = exp (((j : F) / (N : F)) * v i) := by
  let x : T → expDisk hp hsmall := fun i =>
    ⟨v i / (N : F), div_mem_exp_disk hp hsmall hn (hv i)⟩
  let E := analyticDiskExp (expDisk hp hsmall) (expDisk_bound hp hsmall)
  refine ⟨Additive.ofMul (fun i => (E (x i)).toMul), ?_⟩
  intro j i
  change (((E (x i)).toMul ^ j : Fˣ) : F) = _
  rw [diskExp_pow]
  change exp (j • (v i / (N : F))) = _
  rw [nsmul_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]

end Q484.Mixed
