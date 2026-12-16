import Q484.Compression.GridStation
import Q484.Smooth.WaveExpand
import Q484.Smooth.WaveRank

namespace Q484.Smooth
open Q484.Compression

noncomputable section

def waveIndices (x : ℝ) := Finset.range (2*⌊x^3/2⌋₊+1)
def waveBit {m s : ℕ} (t : Fin (m*s) × Bool) :=
  ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val

variable {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*} {I : Type*}
    [Fintype I] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)

set_option maxHeartbeats 1600000 in
theorem wave_rank_transfer {B : Fin m → ℝ}
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (ha : ∀ j i k, ‖A j i k‖ ≤ B j) (hd : ∀ j i k, ‖D j i k‖ ≤ B j)
    (x : ℝ) (hx : 0 ≤ x)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ) (ρ : ℝ)
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A D t u)) - E t u).rank : ℝ) ≤ ρ) :
    let L := gridLeft e (waveLeft f A)
    let R := gridRight e (waveRight f D)
    R * L = 1 ∧ (∀ i k, ‖L i k‖ ≤ ∏ j, ((N : ℝ) * B j)) ∧
    (∀ i k, ‖R i k‖ ≤ ∏ j, ((N : ℝ) * B j)) ∧
    ∀ t : Fin (m*s) × Bool, ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k, ‖w k‖ ≤ 1) ∧
      (∀ k ∈ waveIndices x, |u k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
      ((L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ k ∈ waveIndices x, w k • E t (u k)).rank : ℝ) ≤
        H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
          (waveIndices x).card * ρ := by
  intro L R
  obtain ⟨h,hl,hr,hw⟩ := grid_conditioned_station (s := s) e f A D hda had ha hd x hx
  refine ⟨h,hl,hr,?_⟩
  intro t
  obtain ⟨w,u,hwu,herr⟩ := hw t
  rw [waveStation_expand] at herr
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
    (fun k => distinguishedLift e (piMatrix (waveTerm f A D t (u k))))
    (fun k => E t (u k)) _ ρ herr (fun k hk => hE t _ (hwu k hk).2)

end
end Q484.Smooth

