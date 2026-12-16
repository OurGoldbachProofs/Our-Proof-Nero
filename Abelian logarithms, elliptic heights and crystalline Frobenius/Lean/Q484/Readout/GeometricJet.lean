import Mathlib

namespace Q484.Readout

theorem geometricJet_summable (d : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : Fin d → ℕ => q ^ (∑ i, k i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    apply e.summable_iff.mp
    have hs := summable_mul_of_summable_norm
      (summable_geometric_of_lt_one hq hq1).norm ih.norm
    refine hs.congr ?_
    rintro ⟨m, k⟩
    change q ^ m * q ^ (∑ i, k i) = q ^ (∑ i, (Fin.cons m k : Fin (d + 1) → ℕ) i)
    simp [Fin.sum_univ_succ, pow_add]

end Q484.Readout
