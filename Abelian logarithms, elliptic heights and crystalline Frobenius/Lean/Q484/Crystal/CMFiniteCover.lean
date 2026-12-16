import Mathlib

namespace Q484.Crystal

open Polynomial

/-- For a monic plane presentation of a finite cover, the omitted points
can be bounded by one polynomial even if the chart also inverts a second
function. The last identity is a cleared Bezout relation. -/
theorem finite_cover_spread {k : Type*} [Field k] [IsAlgClosed k]
    (g u a b : Polynomial (Polynomial k)) (d : Polynomial k)
    (hg : g.Monic) (hdeg : g.natDegree ≠ 0) (hd : d ≠ 0)
    (bezout : a * g + b * u = C d) (P : k → Prop)
    (specialize : ∀ x y : k,
      (g.map (evalRingHom x)).eval y = 0 →
      (u.map (evalRingHom x)).eval y ≠ 0 → P x) :
    ∃ f : Polynomial k, f ≠ 0 ∧ ∀ x : k, f.eval x ≠ 0 → P x := by
  refine ⟨d, hd, ?_⟩
  intro x hx
  have hdeg' : (g.map (evalRingHom x)).natDegree ≠ 0 := by
    rw [hg.natDegree_map]
    exact hdeg
  have hdegree : (g.map (evalRingHom x)).degree ≠ 0 := by
    intro h
    apply hdeg'
    simp [Polynomial.natDegree, h]
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (g.map (evalRingHom x)) hdegree
  change (g.map (evalRingHom x)).eval y = 0 at hy
  apply specialize x y hy
  intro hu
  have he := congrArg (fun f : Polynomial (Polynomial k) =>
    (f.map (evalRingHom x)).eval y) bezout
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_C, hy, hu, mul_zero, add_zero] at he
  exact hx he.symm

end Q484.Crystal

