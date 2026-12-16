import Q484.TraceNext.Uniform

namespace Q484.TraceNext
open Q484.Scales Q484.ExtensionsFull Q484.Smooth Q484.Tensor

theorem tierBounds {m D a R E : ℝ} (hm : 0 ≤ m) (hd : 1 ≤ D) (ha : 0 < a)
    (target : Option ℝ) :
    let P := m*D^(2*a)
    let Q := target.elim m (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
    let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
    0 ≤ x ∧ 0 ≤ z' ∧ m ≤ Q ∧ Q ≤ P := by
  have hp := le_mul_of_one_le_right hm (Real.one_le_rpow hd (show 0 ≤ 2*a by positivity))
  cases target <;> simp only [Option.elim] <;>
    exact ⟨by positivity,by positivity,by first | exact hp | exact le_rfl,by first | exact hp | exact le_rfl⟩

theorem tierAt {n k r m H total N s : ℕ} {D η β E a initial : ℝ}
    (target : Option ℝ) (sample : SliceArray H total N s ℂ) :
    let R := smoothR m
    let P := (m:ℝ)*D^(2*a)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R)) (fun _ => x)
    Node n k r m ⌊D⌋₊ η β E Q (stationWeight R initial) x y z' sample →
    AtNode n k r m D 0 η β E a 1 initial target sample := by
  cases target <;> simp only [AtNode,Option.elim,pow_zero,one_mul,imp_self]

end Q484.TraceNext
