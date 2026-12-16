import Q484.Upper.GridTargets

namespace Q484.ExtensionsFull
open Q484.Upper
variable (η : ℝ)
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

def GridSharpTargetsEta {ι : Type} [Fintype ι] {w k d c : ℕ}
    (m D : ℕ) (a : ℝ) (r₀ : (Fin k → Fin d) ≃ ι)
    (target : (Fin k → Fin d) → ℂ) (A : Matrix ι (Fin w) ℤ) (enum : Fin c ≃ ι) (δ : ℝ) : Prop :=
  let ε := (2:ℝ)^(-(m:ℝ)^4)/3
  let A₀ := A.submatrix r₀ id
  let q₀ := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) η
  (∀ i, 0 < q₀ i) ∧
  ∃ u : Fin w → ℂ,

        ∀ {N : ℕ} [NeZero N] [∀ i, NeZero (N*q₀ i)], N = m^k →
        ∀ {G : Type} [AddCommGroup G] [Finite G] (S T : AddSubgroup G), S.index = m →
        let d₀ := (S ⊔ T).index
        ∀ (a₁ : Fin w),
        ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ),
        ∃ M : ℕ,
        (∀ i, (if i = a₁ then tileRows d₀ (∏ j, q₀ j) else 1) * (N * q₀ i) ≤ M) ∧
        (∀ j, ∀ x ∈ gridFrequencySet N d₀ q₀ a₁,
          ‖gridLabelB full (fun _ => u) j x‖ + ((gridFrequencySet N d₀ q₀ a₁).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(x i : ℂ)‖ ≤
              (2:ℝ)^(m^4)) ∧
        ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ +
          ((gridFrequencySet N d₀ q₀ a₁).card : ℝ)^2 * (3*ε) * (2*(M : ℝ)+1)^Fintype.card (Fin w) *
            ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ

set_option maxHeartbeats 2500000 in
theorem nodeSharpTargetsEta (hη : 0 < η) {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (k d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ i in atTop,
      ∀ {ι : Type} [Fintype ι] {w c : ℕ}
        (r₀ : (Fin k → Fin d) ≃ ι) (target : (Fin k → Fin d) → ℂ)
        (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ)
        (enum : Fin c ≃ ι) (u : Fin w → ℂ),
      w ≤ d^k → B * A = 1 →
      (∀ j, ‖fun t => A (enum t) j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ j, sideMultiplier (fun j => ‖fun t => A (enum t) j‖) (D i) (2*a*k) η j ≤ m i) →
      (∀ j, ‖u j‖ ≤ (2 : ℝ)^((m i)^2)) →
      (∀ g, ‖target g - ∑ j, (A (r₀ g) j : ℂ)*u j‖ ≤ (2 : ℝ)^(-4*precision a (m i) (D i)*smoothR (m i)^T)/2) →
      GridSharpTargetsEta η (m i) (D i) a r₀ target A enum
        ((2 : ℝ)^(-4*precision a (m i) (D i)*smoothR (m i)^T)) := by
  filter_upwards [scale.m_top.eventually (frequencyPackage k (d^k+1)),
    scale.precision_square a T, scale.m_top.eventually (eventually_ge_atTop 4),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i size hp2 hm4 hD
  intro ι _ w c r₀ target A B enum u hw hBA hA hq hu ht
  have tol : (2 : ℝ)^(-(m i:ℝ)^4/2) ≤
      2^(-4*precision a (m i) (D i)*smoothR (m i)^T) := by
    have hm4' : 4 ≤ (m i:ℝ) := by exact_mod_cast hm4
    have hm8 : 8 ≤ (m i:ℝ)^2 := by nlinarith
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h8 : 8*(precision a (m i) (D i)*smoothR (m i)^T) ≤ (m i:ℝ)^4 := calc
      _ ≤ 8*(m i:ℝ)^2 := mul_le_mul_of_nonneg_left hp2 (by norm_num)
      _ ≤ (m i:ℝ)^2 * (m i:ℝ)^2 := mul_le_mul_of_nonneg_right hm8 (sq_nonneg _)
      _ = _ := by ring
    linarith only [h8]
  unfold GridSharpTargetsEta
  intro ε A₀ q₀
  refine ⟨side_multiplier_pos (fun j => integral_side_norm_ge_one _ ?_)
    (by exact_mod_cast hD) (by positivity) hη.le, u, ?_⟩
  · intro he
    have hj : (B*A) j j = 1 := by rw [hBA, Matrix.one_apply_eq]
    have hzero (y) : A y j = 0 := by
      obtain ⟨t,rfl⟩ := enum.surjective y
      exact congrFun he t
    simp [Matrix.mul_apply,hzero] at hj
  · intro N _ _ hN G _ _ S T' hi d₀ a₁ σ _ _ full
    have hp : m i ≤ (m i)^(d^k+1) := Nat.le_self_pow (by omega) _
    have hbound (g : Fin k → Fin d) (j : Fin w) : ‖(A₀ g j : ℂ)‖ ≤ 2^((m i)^2) := by
      obtain ⟨t,he⟩ := enum.surjective (r₀ g)
      have hh := (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2^((m i)^2))).mp (hA j) t
      change ‖(A (r₀ g) j : ℂ)‖ ≤ _
      rw [← he, Complex.norm_intCast]
      rwa [Int.norm_eq_abs] at hh
    exact size hN (hw.trans (Nat.le_succ _)) q₀ a₁
      ((target_tile_rows _ (target_sup_index_le S T' hi)).trans hp)
      (fun j => (hq j).trans hp) full A₀ u target _ hbound hu tol ht

end Q484.ExtensionsFull
