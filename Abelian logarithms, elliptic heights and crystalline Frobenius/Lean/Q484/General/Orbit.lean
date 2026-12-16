import Mathlib

namespace Q484.General

open Filter MvPolynomial

variable {ι : Type*} [Fintype ι]

private theorem eventual_scalar_le_nat (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Nat.cast_le.mpr hm)

private theorem integral_bound (f : MvPolynomial ι ℤ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖eval₂Hom (Int.castRingHom ℂ) z f‖ ≤ (m : ℝ)^d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [eventual_scalar_le_nat ‖Int.castRingHom ℂ c‖] with m hm
    intro z _
    simpa using hm
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, eventual_scalar_le_nat 2] with m h₁ h₂ hm
    intro z hz
    have h : (1 : ℝ) ≤ m := by linarith
    rw [map_add, pow_succ]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (m : ℝ)^(max i j) + (m : ℝ)^(max i j) :=
        add_le_add ((h₁ z hz).trans (pow_le_pow_right₀ h (le_max_left i j)))
          ((h₂ z hz).trans (pow_le_pow_right₀ h (le_max_right i j)))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  | mul_X f i hf =>
    obtain ⟨d, hd⟩ := hf
    refine ⟨d + D, ?_⟩
    filter_upwards [hd] with m hm
    intro z hz
    rw [map_mul, eval₂Hom_X', norm_mul, pow_add]
    exact mul_le_mul (hm z hz) ((norm_le_pi_norm z i).trans hz)
      (norm_nonneg _) (by positivity)

variable {κ θ : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]

noncomputable def orbitMap (T : Matrix κ κ (MvPolynomial θ ℤ)) (u : θ → ℂ) :
    (κ → ℂ) →L[ℂ] (κ → ℂ) :=
  (T.map (eval₂Hom (Int.castRingHom ℂ) u)).mulVecLin.toContinuousLinearMap

theorem orbitMap_apply (T : Matrix κ κ (MvPolynomial θ ℤ)) (u : θ → ℂ) (x : κ → ℂ) :
    orbitMap T u x = (T.map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec x := rfl

theorem orbit_growth (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
      ‖u‖ ≤ C * (1 + ‖z‖)^D) (B : ℕ) :
    ∃ r : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m:ℝ)^B →
      ∃ u : θ → ℂ, Z z = orbitMap T u h ∧ ‖orbitMap T u‖ ≤ (m:ℝ)^r := by
  classical
  choose d hd using fun ij : κ × κ => integral_bound (T ij.1 ij.2) ((B+1)*D+1)
  let e := Finset.univ.sup d
  refine ⟨e+1, ?_⟩
  filter_upwards [eventually_all.mpr hd, eventual_scalar_le_nat C,
    eventual_scalar_le_nat 2, eventual_scalar_le_nat (Fintype.card κ)] with m hm hc hm2 hk
  intro z hz
  obtain ⟨u, hu, hbound⟩ := orbit z
  refine ⟨u, hu, ?_⟩
  have h1 : (1:ℝ) ≤ m := by linarith
  have hz' : 1 + ‖z‖ ≤ (m:ℝ)^(B+1) := by
    rw [pow_succ]
    exact (add_le_add (one_le_pow₀ h1) hz).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hm2 (by positivity))
  have hu' : ‖u‖ ≤ (m:ℝ)^((B+1)*D+1) := by
    rw [pow_succ', pow_mul]
    exact hbound.trans (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hz' D)
      (by positivity) (by positivity))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖∑ j, eval₂Hom (Int.castRingHom ℂ) u (T i j) * v j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : κ, (m:ℝ)^e * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      have hij : d (i,j) ≤ e := Finset.le_sup (f := d) (Finset.mem_univ _)
      exact mul_le_mul ((hm (i,j) u hu').trans (pow_le_pow_right₀ h1 hij))
        (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
    _ = (Fintype.card κ : ℝ) * ((m:ℝ)^e * ‖v‖) := by simp
    _ ≤ _ := by
      rw [pow_succ', mul_assoc (m:ℝ)]
      exact mul_le_mul_of_nonneg_right hk (by positivity)

end Q484.General
