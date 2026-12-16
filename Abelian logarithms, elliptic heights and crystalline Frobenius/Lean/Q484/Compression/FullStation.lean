import Q484.Compression.FullBasis
import Q484.Compression.FullTranslation

noncomputable section
namespace Q484.Compression
open Q484.Smooth

variable {H m N s : ℕ} [NeZero N] {Y F I : Type*}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)

theorem full_grid_station {B : ℝ} (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ i k, ‖D i k‖ ≤ B)
    (x : ℝ) (hx : 0 ≤ x) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    R * L = 1 ∧ (∀ i k, ‖L i k‖ ≤ (N:ℝ)^m * B) ∧
      (∀ i k, ‖R i k‖ ≤ (N:ℝ)^m * B) ∧
    ∀ t : Fin (m*s) × Bool,
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * ⌊x^3/2⌋₊) ∧
      ((L * Matrix.diagonal (gridValue N s m H x t) * R -
        distinguishedLift e (fullWaveStation f A D x t w u)).rank : ℝ) ≤
        H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N:ℝ)^(m-1)) := by
  intro L R
  obtain ⟨h,hl,hr⟩ := full_grid_basis e f A D hda ha hd
  refine ⟨h,hl,hr,?_⟩
  intro t r
  obtain ⟨w,u,hw,he⟩ := full_translation_rank N x hx t
  refine ⟨w,u,hw,?_⟩
  refine ((Nat.cast_le (α := ℝ)).mpr (full_grid_rank e f A D x t w u)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Q484.Compression
