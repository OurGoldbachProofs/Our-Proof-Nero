import Q484.Compression.GridStationDefs
noncomputable section
namespace Q484.Compression
open Q484.Smooth

variable {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*} {I : Type*}
    [Fintype I] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)

set_option maxHeartbeats 350000 in
theorem waveStation_error {B : Fin m → ℝ}
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (ha : ∀ j i k, ‖A j i k‖ ≤ B j) (hd : ∀ j i k, ‖D j i k‖ ≤ B j)
    (x : ℝ) (hx : 0 ≤ x) (t : Fin (m*s) × Bool) :
    let a := gridActive t
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * ⌊x^3/2⌋₊) ∧
      ((waveLeft f A a * Matrix.diagonal (gridFactor N s m x t a) * waveRight f D a -
        waveStation f A D x t w u a).rank : ℝ) ≤ 8 * (1/x) * N + 4 * (2 : ℝ)^r := by
  intro a r
  obtain ⟨w,u,hw,herr⟩ := conditionedStation_fixed ⌊x^3/2⌋₊ r N t.2
    (show 0 ≤ 1/x by positivity) (f a) (A a) (D a) (hda a) (had a) (ha a) (hd a)
  refine ⟨w,u,hw,?_⟩
  have hfactor : gridFactor N s m x t a = fun z : Fin N =>
      (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) t.2
        ((2 : ℝ)^r * (z.val / (N : ℝ))) : ℂ) := by
    funext z
    simp only [gridFactor, a, r, ↓reduceIte]
  rw [hfactor, waveStation, if_pos (show a = gridActive t from rfl)]
  unfold waveLeft waveRight
  exact herr

set_option maxHeartbeats 400000 in
theorem grid_conditioned_station {B : Fin m → ℝ}
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (ha : ∀ j i k, ‖A j i k‖ ≤ B j) (hd : ∀ j i k, ‖D j i k‖ ≤ B j)
    (x : ℝ) (hx : 0 ≤ x) :
    let L := gridLeft e (waveLeft f A)
    let R := gridRight e (waveRight f D)
    R * L = 1 ∧ (∀ i k, ‖L i k‖ ≤ ∏ j, ((N : ℝ) * B j)) ∧
    (∀ i k, ‖R i k‖ ≤ ∏ j, ((N : ℝ) * B j)) ∧
    ∀ t : Fin (m*s) × Bool,
    let a := gridActive t
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * ⌊x^3/2⌋₊) ∧
      ((L * Matrix.diagonal (gridValue N s m H x t) * R -
        distinguishedLift e (piMatrix (waveStation f A D x t w u))).rank : ℝ) ≤
        H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) *
          ∏ k ∈ Finset.univ.erase a, (Fintype.card (Y k) : ℝ)) := by
  intro L R
  have hh (j : Fin m) := conditionedStation_basis N (f j) (A j) (D j)
    (hda j) (had j) (ha j) (hd j)
  obtain ⟨hr,hl,hp⟩ := distinguishedProduct_explicit e (waveLeft f A) (waveRight f D)
    (fun j => (hh j).1) (B := fun j => (N : ℝ) * B j)
    (fun j => (hh j).2.1) (fun j => (hh j).2.2)
  refine ⟨hr,hl,hp,?_⟩
  intro t a r
  obtain ⟨w,u,hw,herr⟩ := waveStation_error f A D hda had ha hd x hx t
  refine ⟨w,u,hw,?_⟩
  have h := gridStation_rank e (waveLeft f A) (waveRight f D) x t
    (waveStation f A D x t w u) (fun j hj => by rw [waveStation, if_neg hj])
  refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right herr (by positivity))
    (by positivity)

end Q484.Compression

