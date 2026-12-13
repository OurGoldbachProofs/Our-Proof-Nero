import Mathlib
open MeasureTheory Filter
namespace Sym.Average

theorem rotation_powers {Ω K : Type*} [MeasurableSpace Ω] [AddCommGroup K] {P : Measure Ω}
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    {z : Ω → K} {α : K} (step : ∀ᵐ x ∂P, z (T 1 x) = z x + α) :
    ∀ᵐ x ∂P, ∀ n : ℤ, z (T n x) = z x + n • α := by
  have moves : ∀ᵐ x ∂P, ∀ n : ℤ, z (T (1+n) x) = z (T n x) + α := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [(hT n).quasiMeasurePreserving.ae step] with x hx
    rw [← grp]
    exact hx
  filter_upwards [moves] with x hx n
  induction n using Int.induction_on with
  | zero => simp [idT]
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, hx, ih, add_zsmul, one_zsmul]
    abel
  | pred n ih =>
    have h := hx (-(n : ℤ) - 1)
    rw [show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by ring, ih] at h
    rw [sub_zsmul, one_zsmul, ← add_assoc, h]
    abel
#print axioms rotation_powers
end Sym.Average
