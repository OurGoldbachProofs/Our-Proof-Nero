import GapsBVCore
import BombieriVinogradov.Definitions.Statement
open Finset Filter
namespace Gaps

theorem bv_of_bv (hb : BombieriVinogradov) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1/3 : ℝ)⌋₊, ⨆ a : (ZMod q)ˣ,
      |((Real.primeCountingZMod (2 * N : ℝ) q a : ℝ) - Real.primeCountingZMod (N : ℝ) q a) -
       ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / q.totient| ≤
      (N : ℝ) / (Real.log N)^A := by
  obtain ⟨C,hc,h⟩ := hb (1/3) (by norm_num) ((A+1 : ℕ) : ℝ) (by norm_num)
  have b := dyadic_bound
    (fun x q a => (Real.primeCountingZMod x q a : ℝ) - _root_.pi x / q.totient) A C hc
    (fun x hx => by simpa only [Real.rpow_natCast] using h x hx)
  filter_upwards [b] with N hN
  refine le_trans (sum_le_sum fun q hq => ?_) hN
  apply le_of_eq
  apply iSup_congr
  intro a
  have eq : (2 * (N : ℝ)) = ((2*N : ℕ) : ℝ) := by push_cast; rfl
  simp only [_root_.pi,eq,Nat.floor_natCast]
  congr 1
  ring
#print axioms bv_of_bv
end Gaps
