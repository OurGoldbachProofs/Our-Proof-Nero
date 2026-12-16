import Q484.Compression.FullStationDefs
import Q484.Compression.FullColumns
import Q484.Compression.FullLift
import Q484.Compression.FullWave

noncomputable section
namespace Q484.Compression
open Q484.Smooth

variable {H m N s : ℕ} [NeZero N] {Y F I : Type*}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)

theorem full_grid_basis {B : ℝ} (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ i k, ‖D i k‖ ≤ B) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    R * L = 1 ∧ (∀ i k, ‖L i k‖ ≤ (N:ℝ)^m * B) ∧
      (∀ i k, ‖R i k‖ ≤ (N:ℝ)^m * B) := by
  intro L R
  let W := tensorWave (Fin m) N
  have h := full_columns_inverse f A D W W⁻¹ hda (tensorWave_inv_mul (Fin m) N)
  obtain ⟨hr,hl⟩ := full_columns_bounds f A D W W⁻¹ ha hd
    (fun i j => (tensorWave_norm i j).le) tensorWave_inv_norm_le
  have hh := fullLift e _ _ h hl hr
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hh
  exact hh

theorem wave_transport_rank {X : Type*} [Fintype X] [DecidableEq X]
    (U : Matrix Y X ℂ) (V : Matrix X Y ℂ) (W T Z : Matrix X X ℂ)
    (h : W * W⁻¹ = 1) :
    (U * W * Z * (W⁻¹ * V) - U * T * V).rank ≤ (W * Z - T * W).rank := by
  have he : U * W * Z * (W⁻¹ * V) - U * T * V =
      U * (W * Z - T * W) * (W⁻¹ * V) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc U,
      Matrix.mul_assoc U (T * W), Matrix.mul_assoc T, ← Matrix.mul_assoc W, h,
      Matrix.one_mul, Matrix.mul_assoc U T]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem full_grid_rank (x : ℝ) (t : Fin (m*s) × Bool) (w : ℕ → ℂ) (u : ℕ → ℤ) :
    let W := tensorWave (Fin m) N
    let g := gridFactor N s m x t
    (fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
      distinguishedLift e (fullWaveStation f A D x t w u)).rank ≤
      H * (W * Matrix.diagonal (fun y : Fin m → Fin N => ∏ j, g j (y j)) -
        fullTranslation N x t w u * W).rank := by
  intro W g
  have hg : gridValue N s m H x t = fun y : testGrid H m N => ∏ j, g j (y.2 j) :=
    funext (gridValue_prod N s m H x t)
  unfold fullGridLeft fullGridRight fullWaveStation
  rw [hg, distinguishedLift_diagonal e _ _ (fun y : Fin m → Fin N => ∏ j, g j (y j))]
  exact (distinguishedLift_rank_sub e _ _).trans (Nat.mul_le_mul_left H
    (wave_transport_rank _ _ W _ _ (tensorWave_mul_inv (Fin m) N)))

end Q484.Compression
