import Q484.MovingCompare.JetShiftWord
import Q484.Tensor.ActualRank

namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {Ξ X : Type} [Fintype X] [DecidableEq X] {m s : ℕ}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

theorem ShiftWord.relative_rank {u : ℕ} (hu : 2 ≤ u) (hx : Fintype.card X ≤ 2^(u/2))
    (hr : r ≤ Fintype.card X / (2*u^500))
    (he : (waveIndices x).card * v.q ≤ Fintype.card X / (4*u^500))
    (hf : (waveIndices x).card * v.w ≤ Fintype.card X / (4*u^500)) :
    (v.orbit.ρ : ℝ) ≤ (Fintype.card X : ℝ) * ((u:ℝ)^500)⁻¹ := by
  have h := actualRank (A := Fintype.card X) (I := 1) (Y := 1) (n := 1)
    x (fun _ : Unit => v.q) (fun _ => v.w) hu (by simp : Fintype.card X ≤ Fintype.card X * 1 * 1)
    (by simpa using hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self u 2)))
    hr (fun _ => by simpa using he) (fun _ => by simpa using hf)
  rw [ShiftWord.orbit_ρ]
  simpa only [ShiftWord.ρ,one_mul,Nat.cast_one,mul_one] using h.2 ()

end Q484.MovingCompare
