import Q484.Compression.FullStationDefs
import Q484.Compression.FullShift
import Q484.Smooth.Station

noncomputable section
namespace Q484.Compression
open Q484.Smooth

variable {m N s : ℕ} [NeZero N]

theorem full_wave_rank (a : Fin m) (g : Fin m → Fin N → ℂ)
    (hoff : ∀ j, j ≠ a → g j = fun _ => 1)
    (T : Matrix (Fin N) (Fin N) ℂ) :
    let W := tensorWave (Fin m) N
    let B := piMatrix (X := fun _ : Fin m => Fin N) (Y := fun _ => Fin N)
      (fun j => if j = a then T else 1)
    (W * Matrix.diagonal (fun y : Fin m → Fin N => ∏ j, g j (y j)) - B * W).rank ≤
      (waveMatrix N * Matrix.diagonal (g a) - T * waveMatrix N).rank * N^(m-1) := by
  intro W B
  let P := fun j => waveMatrix N * Matrix.diagonal (g j)
  let Q := fun j : Fin m => (if j = a then T else 1) * waveMatrix N
  have h : ∀ j, j ≠ a → P j = Q j := by
    intro j hj
    simp [P,Q,hj,hoff j hj]
  unfold W B tensorWave
  rw [← piMatrix_diagonal g, piMatrix_mul, piMatrix_mul]
  refine (rank_piMatrix_difference_single P Q a h).trans_eq ?_
  simp [P,Q,Finset.card_erase_of_mem]

theorem full_translation_rank (N : ℕ) [NeZero N] (x : ℝ) (hx : 0 ≤ x)
    (t : Fin (m*s) × Bool) :
    let W := tensorWave (Fin m) N
    let g := gridFactor N s m x t
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * ⌊x^3/2⌋₊) ∧
      ((W * Matrix.diagonal (fun y : Fin m → Fin N => ∏ j, g j (y j)) -
        fullTranslation N x t w u * W).rank : ℝ) ≤
        (8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N : ℝ)^(m-1) := by
  intro W g r
  obtain ⟨w,u,hw,hr⟩ := smoothStation ⌊x^3/2⌋₊ r N t.2 (show 0 ≤ 1/x by positivity)
  refine ⟨w,u,hw,?_⟩
  have hf : g (gridActive t) = fun z : Fin N =>
      (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) t.2
        ((2 : ℝ)^r * (z.val / (N : ℝ))) : ℂ) := by
    funext z
    simp only [g,gridFactor,r,↓reduceIte]
  unfold fullTranslation
  rw [← fullShift]
  have h := full_wave_rank (gridActive t) g (gridFactor_inactive N s m x t)
    (∑ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), w k • cyclicShift N (u k))
  refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,hf]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

end Q484.Compression
