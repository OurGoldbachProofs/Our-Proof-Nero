import Q484.Scales.CoordinateSample
import Q484.Scales.TensorBudget

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem orbit_conditioned {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] {H N n u : ℕ}
    (e : X ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ Z)
    (A : Matrix Y Z ℂ) (D : Matrix Z Y ℂ) (hda : D * A = 1)
    (hH : 0 < H) (hu : 2 ≤ u) (hdim : Fintype.card X ≤ 2^(u/2))
    {W bound : ℝ} (hw : 0 ≤ W) (hb : bound ≤ 2^W)
    (ha : ∀ i j, ‖A i j‖ ≤ bound) (hd : ∀ i j, ‖D i j‖ ≤ bound) :
    let E₀ := ⌊W⌋₊
    (E₀:ℝ) ≤ W ∧ (∀ i j, ‖A i j‖ ≤ bound) ∧ (∀ i j, ‖D i j‖ ≤ bound) ∧
      (N:ℝ)^n * bound ≤ 2^(gridM u E₀) := by
  intro E₀
  refine ⟨Nat.floor_le hw,ha,hd,?_⟩
  have hY : Fintype.card Z ≤ Fintype.card Y := by
    have h := (Matrix.rank_mul_le_left D A).trans D.rank_le_card_width
    rw [hda] at h
    simpa using h
  have hf : N^n ≤ Fintype.card Y := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using (Fintype.card_le_of_embedding f).trans hY
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin] at hdim
  have hn : (N:ℝ)^n ≤ (2:ℝ)^(u/2) := by
    exact_mod_cast hf.trans ((Nat.le_mul_of_pos_left _ hH).trans hdim)
  have hE : bound ≤ (2:ℝ)^(E₀+1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one W).le)
  refine (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (N:ℝ)^n)).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^(E₀+1))).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hu' : u ≤ u^400 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : 1 ≤ 400)
  unfold gridM
  omega

theorem eventual_orbit_conditioned {m D₀ : ℕ → ℕ} (scale : PaperScale m D₀) (k C : ℕ) :
    ∀ᶠ i in atTop,
    let u := auxU k (m i)
    let R := smoothR (m i)
    ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
      {H N n : ℕ} (e : X ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ Z)
      (A : Matrix Y Z ℂ) (D : Matrix Z Y ℂ), D * A = 1 →
      0 < H → 2 ≤ u → Fintype.card X ≤ 2^(u/2) →
      ∀ (M₀ A₀ H₂ : ℝ) (count : ℕ), M₀ ≤ R^C → A₀ ≤ R^C → H₂ ≤ R^C →
      count ≤ u →
      let bound := Real.exp ((m i:ℝ) * (2*M₀+A₀+H₂)) ^ count
      (∀ i j, ‖A i j‖ ≤ bound) → (∀ i j, ‖D i j‖ ≤ bound) →
      let E₀ := ⌊(m i:ℝ)*R^(C+1)⌋₊
      (E₀:ℝ) ≤ (m i:ℝ)*R^(C+1) ∧ (∀ i j, ‖A i j‖ ≤ bound) ∧
      (∀ i j, ‖D i j‖ ≤ bound) ∧ (N:ℝ)^n * bound ≤ 2^(gridM u E₀) := by
  filter_upwards [scale.coordinate_sample k (C:ℝ)] with i hi
  intro u R X Y Z _ _ _ _ H N n e f A D hda hH hu hdim M₀ A₀ H₂ count hM hA hH₂ hn bound ha hd
  have hb : bound ≤ (2:ℝ)^((m i:ℝ)*R^(C+1)) := by
    dsimp only at hi
    simp only [show (C:ℝ)+1 = ((C+1:ℕ):ℝ) by norm_cast, Real.rpow_natCast] at hi
    exact hi M₀ A₀ H₂ count hM hA hH₂ hn
  have hr : 0 < R := smoothR_pos _
  exact orbit_conditioned e f A D hda hH hu hdim (by positivity) hb ha hd

end Q484.MovingCompare
