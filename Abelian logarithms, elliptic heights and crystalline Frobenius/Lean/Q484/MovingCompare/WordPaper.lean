import Q484.MovingCompare.ShiftRank
import Q484.MovingCompare.LetterInput

namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {Ξ X : Type} [Fintype X] [DecidableEq X] {m s : ℕ}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

theorem ShiftWord.paper_volume {u H N A I : ℕ}
    (hu : 2 ≤ u) (hcap : H*N^m ≤ 2^(u/2))
    (hvol : ∀ a ρ : ℕ, 0 < a → (Fin a ≃ sliceData H m N s) →
      (ρ:ℝ) ≤ ((H*N^m:ℕ):ℝ)*((u:ℝ)^500)⁻¹ →
      LetterVolume (m*s) a u A I H ρ)
    (data : Fin d ≃ sliceData H m N s) (hd : 0 < d)
    (hX : Fintype.card X = H*N^m)
    (ha : Fintype.card v.A = A) (hi : Fintype.card v.I = I) (hh : Fintype.card v.H = H)
    (hr : r ≤ Fintype.card X / (2*u^500))
    (he : (waveIndices x).card * v.q ≤ Fintype.card X / (4*u^500))
    (hf : (waveIndices x).card * v.w ≤ Fintype.card X / (4*u^500)) :
    LetterVolume (m*s) d u (Fintype.card v.A) (Fintype.card v.I)
      (Fintype.card v.H) v.orbit.ρ := by
  have h := v.relative_rank hu (hX.trans_le hcap) hr he hf
  rw [hX] at h
  rw [ha,hi,hh]
  exact hvol d _ hd data h

end Q484.MovingCompare
