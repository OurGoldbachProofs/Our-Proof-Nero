import Q484.Compression.FullStation
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
open Q484.Compression

noncomputable section

variable {H m N s : ℕ} [NeZero N] {Y F I : Type*}
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)

def fullWaveTerm (t : Fin (m*s) × Bool) (u : ℤ) : Matrix Y Y ℂ :=
  A.submatrix id f * tensorCyclicShift N (Pi.single (gridActive t) u) * D.submatrix f id

theorem fullWaveStation_expand (x : ℝ) (t : Fin (m*s) × Bool)
    (w : ℕ → ℂ) (u : ℕ → ℤ) :
    distinguishedLift e (fullWaveStation f A D x t w u) =
      ∑ k ∈ waveIndices x, w k • distinguishedLift e (fullWaveTerm f A D t (u k)) := by
  simp only [fullWaveStation, fullTranslation, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, waveIndices, fullWaveTerm]
  ext i j : 1
  have he (M : Matrix Y Y ℂ) : distinguishedLift e M i j =
      (1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e j).1 * M (e i).2 (e j).2 := rfl
  simp only [he, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [Fintype I] [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]

set_option maxHeartbeats 1600000 in
theorem full_rank_transfer {B : ℝ}
    (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ i k, ‖D i k‖ ≤ B)
    (x : ℝ) (hx : 0 ≤ x)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ) (ρ : ℝ)
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    R * L = 1 ∧ (∀ i k, ‖L i k‖ ≤ (N : ℝ)^m * B) ∧
    (∀ i k, ‖R i k‖ ≤ (N : ℝ)^m * B) ∧
    ∀ t : Fin (m*s) × Bool, ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k, ‖w k‖ ≤ 1) ∧
      (∀ k ∈ waveIndices x, |u k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
      ((L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ k ∈ waveIndices x, w k • E t (u k)).rank : ℝ) ≤
        H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
          (waveIndices x).card * ρ := by
  intro L R
  obtain ⟨h,hl,hr,hw⟩ := full_grid_station (s := s) e f A D hda ha hd x hx
  refine ⟨h,hl,hr,?_⟩
  intro t
  obtain ⟨w,u,hwu,herr⟩ := hw t
  rw [fullWaveStation_expand] at herr
  let v := fun k => if k ∈ waveIndices x then w k else 0
  refine ⟨v,u,?_,fun k hk => (hwu k hk).2,?_⟩
  · intro k
    by_cases hk : k ∈ waveIndices x
    · simpa [v,hk] using (hwu k hk).1
    · simp [v,hk]
  have eq : (∑ k ∈ waveIndices x, v k • E t (u k)) =
      ∑ k ∈ waveIndices x, w k • E t (u k) := by
    exact Finset.sum_congr rfl fun k hk => by simp [v,hk]
  rw [eq]
  exact waveRank (waveIndices x) w _
    (fun k => distinguishedLift e (fullWaveTerm f A D t (u k)))
    (fun k => E t (u k)) _ ρ herr (fun k hk => hE t _ (hwu k hk).2)

end
end Q484.Smooth


