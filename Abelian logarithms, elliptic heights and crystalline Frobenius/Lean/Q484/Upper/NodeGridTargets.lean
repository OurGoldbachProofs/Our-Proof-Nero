import Q484.Upper.GridTargets

namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem nodeGridTargets {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (k d : ℕ) :
    ∀ᶠ i in atTop,
      ∀ {ι : Type} [Fintype ι] {w c : ℕ}
        (r₀ : (Fin k → Fin d) ≃ ι) (target : (Fin k → Fin d) → ℂ)
        (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
        (enum : Fin c ≃ ι) (u : Fin w → ℂ),
      w ≤ d^k → B * A = 1 →
      (∀ j, ‖fun t => A (enum t) j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ j, sideMultiplier (fun j => ‖fun t => A (enum t) j‖) (D i) (2*a*k) (1/2) j ≤ m i) →
      (∀ j, ‖u j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ g, ‖target g - ∑ j, (A (r₀ g) j : ℂ)*u j‖ ≤ (2 : ℝ)^(-4*precision a (m i) (D i))/2) →
      GridTargets (m i) (D i) a r₀ target A enum := by
  filter_upwards [scale.m_top.eventually (frequencyPackage k (d^k+1)),
    target_tolerance scale ha 0 le_rfl,
    scale.D_top.eventually (eventually_ge_atTop 1)] with i size tol hD
  intro ι _ w c r₀ target A B enum u hw hBA hA hq hu ht
  unfold GridTargets
  intro ε A₀ q₀
  refine ⟨side_multiplier_pos (fun j => integral_side_norm_ge_one _ ?_)
    (by exact_mod_cast hD) (by positivity) (by norm_num), u, ?_⟩
  · intro he
    have hj : (B*A) j j = 1 := by rw [hBA, Matrix.one_apply_eq]
    have hzero (y) : A y j = 0 := by
      obtain ⟨t,rfl⟩ := enum.surjective y
      exact congrFun he t
    simp [Matrix.mul_apply,hzero] at hj
  · intro N _ _ hN G _ _ S T hi d₀ a₁ σ _ _ full
    have hp : m i ≤ (m i)^(d^k+1) := Nat.le_self_pow (by omega) _
    have hbound (g : Fin k → Fin d) (j : Fin w) : ‖(A₀ g j : ℂ)‖ ≤ 2^((m i)^2) := by
      obtain ⟨t,he⟩ := enum.surjective (r₀ g)
      have hh := (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2^((m i)^2))).mp (hA j) t
      change ‖(A (r₀ g) j : ℂ)‖ ≤ _
      rw [← he, Complex.norm_intCast]
      rwa [Int.norm_eq_abs] at hh
    exact size hN (hw.trans (Nat.le_succ _)) q₀ a₁
      ((target_tile_rows _ (target_sup_index_le S T hi)).trans hp)
      (fun j => (hq j).trans hp) full A₀ u target _ hbound hu tol.2.2.2 ht

end Q484.Upper
