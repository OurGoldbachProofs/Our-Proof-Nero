import Q484.Local.CorrectedFiniteMatrix

namespace Q484.Local
open NumberField MvPolynomial

variable {F : Type*} [Field F] [NumberField F] {t N : ℕ}

theorem finite_factorial_inv_le (l : FinitePlace F) (ht : t ≤ N) (c : ℕ) :
    (l ((t.factorial : F) ^ c))⁻¹ ≤ (l ((N.factorial : F) ^ c))⁻¹ := by
  have hpos : 0 < l ((N.factorial : F) ^ c) := l.val.pos (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero N))
  apply inv_anti₀ hpos
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial ht
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  have h : l (k : F) ≤ 1 := hna.apply_natCast_le_one (by simp) (map_one l)
  change l ((N.factorial : F) ^ c) ≤ l ((t.factorial : F) ^ c)
  rw [hk, Nat.cast_mul, mul_pow, map_mul l, map_pow l (k : F)]
  exact mul_le_of_le_one_right (l.val.nonneg _)
    (pow_le_one₀ (l.val.nonneg _) h)

theorem finite_group_bound (l : FinitePlace F) (ht : t ≤ N) (B c : ℕ) (b : ℝ) :
    max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b * (l ((t.factorial : F) ^ c))⁻¹) ≤
    max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b * (l ((N.factorial : F) ^ c))⁻¹) :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (finite_factorial_inv_le l ht c) (by positivity))

theorem receiving_group_denominator {K : Type*} [NormedField K]
    (σ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ht : t ≤ N) (c B : ℕ) :
    ‖σ ((t.factorial : F)^c * 2^B)‖⁻¹ ≤ ‖σ ((N.factorial : F)^c * 2^B)‖⁻¹ := by
  apply inv_anti₀ (show 0 < ‖σ ((N.factorial : F)^c * 2^B)‖ from norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero N)) (pow_ne_zero _ (by norm_num)))))
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial ht
  have h (n : ℕ) : ‖σ (n : F)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, map_add, map_one]
      exact (ultra _ _).trans (max_le ih (norm_one.le))
  rw [hk, Nat.cast_mul, mul_pow, mul_right_comm, map_mul, norm_mul,
    map_pow σ (k : F), norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h k))

variable {I D W S T : Type*} [Fintype I]
  [Fintype D] [DecidableEq D] {c : ℕ}

/-- A common approximant V acts on every frequency and receiving place.
The exceptional rows depend only on the estimating place l. -/
theorem corrected_finite_matrix_uniform (ht : t ≤ N) (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : FinitePlace F → Finset (Fin t)) (b M : FinitePlace F → ℝ)
    (B : ℕ) (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - V h j) ≤
      (l ((2 : F) ^ B))⁻¹ / M l) :
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : FinitePlace F) w u d i k n, l (A w u d (i,k) (i,n)) ≤ M l) →
    (∀ (l : FinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      l (A w u d (i,k) (i,n)) ≤ (2 : ℝ) ^ b l) →
    ∀ (l : FinitePlace F) w u i j (d : T →₀ ℕ),
      l (((shift w u).map (fun q => q.coeff d) *
        reindexedCorrection (e w) V : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((N.factorial : F) ^ c))⁻¹) := by
  intro A block hfull hreg l w u i j d
  exact (corrected_finite_matrix e V shift bad b M B hm hc hv block hfull hreg
    l w u i j d).trans (finite_group_bound l ht B c (b l))

end Q484.Local


