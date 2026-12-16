import Q484.AddChange.GlobalIdeal
import Q484.PositiveSection.LetterRates
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.GlobalShiftJointField
import Q484.Criterion.DiscYScale

namespace Q484.Main
open Q484.PositiveSection Q484.Smooth Q484.Scales Q484.Corners Q484.Compression
open NumberField Filter

/-- The identity slot records the correction itself. A single ideal,
raised to the number of registers, clears every repeated diagonal block. -/
theorem jet_corr_budget {Base K : Type} [Field Base] [NumberField Base]
    [Field K] [NumberField K] [Algebra Base K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (Λ T R : Type) [DecidableEq Λ] [DecidableEq T] [Fintype R]
    {G Ξ : Type} [Fintype G] [DecidableEq G] {d J : ℕ}
    [DecidableEq (JetIndex d J)]
    (Z : Ξ → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    {W H : ℝ} (rate : letterRates p place W (fun i : Option Ξ => Option.elim i 1 Z * U))
    (hb : (Fintype.card R : ℝ) * (W * Real.log 2) ≤ H) :
    let corr := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))
    ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧ normalizedLogNorm den ≤ H ∧
      (∀ i j, IdealClears den (corr i j)) ∧
      ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Real.exp H := by
  intro corr
  obtain ⟨_,ha,D,hD,hcost,hclear⟩ := rate
  have h := Q484.AddChange.global_ideal (fun _ : R => D) (W * Real.log 2)
    (fun _ => hD) (fun _ => hcost)
  refine ⟨_,h.1,h.2.1.trans hb,?_,?_⟩
  · have hh : ∀ i j, IdealClears D (U i j) := by
      simpa only [Option.elim_none, Matrix.one_mul] using hclear none
    rintro ⟨l,i⟩ ⟨l',j⟩
    by_cases he : l = l'
    · subst l'
      simpa [corr, globalBlocks, Matrix.blockDiagonal_apply] using
        globalShiftJointField_clears T (fun _ : R => U) (fun _ => D) (fun _ => hh) i j
    · simp only [corr, globalBlocks, Matrix.submatrix_apply, Prod.swap_prod_mk,
        Matrix.blockDiagonal_apply, if_neg he]
      exact fun _ _ => ⟨0, by simp⟩
  · intro τ
    have hh : ∀ i j, ‖τ (U i j)‖ ≤ (2:ℝ)^W := by
      simpa only [Option.elim_none, Matrix.one_mul] using ha τ none
    have bound : (∏ _ : R, (2:ℝ)^W) ≤ Real.exp H := by
      rw [Finset.prod_const, Finset.card_univ, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        ← Real.exp_nat_mul, mul_comm (Real.log 2)]
      exact Real.exp_le_exp.mpr hb
    rintro ⟨l,i⟩ ⟨l',j⟩
    by_cases he : l = l'
    · subst l'
      simpa [corr, globalBlocks, Matrix.blockDiagonal_apply] using
        (globalShiftJointField_bound T (fun _ : R => U) τ (fun _ => (2:ℝ)^W)
          (fun _ => by positivity) (fun _ => hh) i j).trans bound
    · simp [corr, globalBlocks, Matrix.blockDiagonal_apply, he, (Real.exp_pos H).le]

theorem jet_corr_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (E b : ℝ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    (Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊) : ℝ) *
      ((m i:ℝ)*R^E * Real.log 2) ≤ precision a (m i) (D i) * R^b := by
  filter_upwards [Q484.Criterion.discYScale h k,
    (h.R_D (1+E-b) (show 0 < 2*a by positivity)).bound zero_lt_one] with i hy hd
  intro R
  have hr : 0 < R := smoothR_pos _
  have hD : R^(1+E-b) ≤ (D i:ℝ)^(2*a) := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (smoothR_pos (m i)).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hd
  have hy' : (Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊) : ℝ) ≤ R :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hy
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hab : R * R^E ≤ (D i:ℝ)^(2*a)*R^b := by
    rw [Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_one] at hD
    exact (div_le_iff₀ (by positivity : 0 < R^b)).mp hD
  calc
    _ ≤ R * ((m i:ℝ)*R^E * 1) := by
      exact mul_le_mul hy' (mul_le_mul_of_nonneg_left hlog (by positivity))
        (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity) hr.le
    _ = (m i:ℝ) * (R * R^E) := by ring
    _ ≤ (m i:ℝ) * ((D i:ℝ)^(2*a)*R^b) := mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Q484.Main
#print axioms Q484.Main.jet_corr_budget
#print axioms Q484.Main.jet_corr_scale
