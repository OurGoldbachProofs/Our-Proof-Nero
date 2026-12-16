import Q484.Height.Quadratic

namespace Q484.Signed

open Q484.Height

variable {L : Type*} [Field L] [CharZero L]

/-- Lines 3841–3869. Take logarithms of the two squared identities
on the small disk. The choices of square roots disappear. -/
theorem cm_sigma_log (log : L → L)
    (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    {D S R d s e l μ z : L} {n : ℕ}
    (hD : D ≠ 0) (hS : S ≠ 0) (hR : R ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (he : e ≠ 0) (den : D ^ 2 = R * d ^ (2 * n))
    (sig : S ^ 2 = R * s ^ (2 * n) * e) (hexp : log e = -l * μ * z ^ 2) :
    2 * log (D / S) = (n : L) * (2 * log (d / s)) + l * μ * z ^ 2 := by
  have h1 : log 1 = 0 := by
    have h := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linear_combination -h
  have hp (a : L) (ha : a ≠ 0) (m : ℕ) : log (a ^ m) = (m : L) * log a := by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hm _ _ (pow_ne_zero m ha) ha, ih, Nat.cast_succ]
      ring
  have hdiv (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
      log (a / b) = log a - log b := by
    have h := hm _ _ (div_ne_zero ha hb) hb
    rw [div_mul_cancel₀ _ hb] at h
    exact eq_sub_iff_add_eq.mpr h.symm
  have a := congrArg log den
  have b := congrArg log sig
  rw [hp _ hD, hm _ _ hR (pow_ne_zero _ hd), hp _ hd] at a
  rw [hp _ hS, hm _ _ (mul_ne_zero hR (pow_ne_zero _ hs)) he,
    hm _ _ hR (pow_ne_zero _ hs), hp _ hs, hexp] at b
  push_cast at a b
  rw [hdiv _ _ hD hS, hdiv _ _ hd hs]
  linear_combination a - b

/-- The three arguments are restricted to the marked points and sums.
No logarithm at a zero denominator is used. -/
theorem cm_sigma_polar {G : Type*} [AddCommGroup G]
    (log : L → L) (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    (D S R d s e q : G → L) (l μ : L) (n : ℕ) (x y : G)
    (hq : q (x + y) = q x + q y)
    (data : ∀ w, w = x ∨ w = y ∨ w = x + y →
      D w ≠ 0 ∧ S w ≠ 0 ∧ R w ≠ 0 ∧ d w ≠ 0 ∧ s w ≠ 0 ∧ e w ≠ 0 ∧
      D w ^ 2 = R w * d w ^ (2 * n) ∧ S w ^ 2 = R w * s w ^ (2 * n) * e w ∧
      log (e w) = -l * μ * q w ^ 2) :
    heightPolar (fun w => 2 * log (D w / S w)) x y =
      (n : L) * heightPolar (fun w => 2 * log (d w / s w)) x y +
        l * μ * (q x * q y) := by
  have h (w : G) (hw : w = x ∨ w = y ∨ w = x + y) :
      2 * log (D w / S w) = (n : L) * (2 * log (d w / s w)) + l * μ * q w ^ 2 := by
    obtain ⟨hD, hS, hR, hd, hs, he, den, sig, hexp⟩ := data w hw
    exact cm_sigma_log log hm hD hS hR hd hs he den sig hexp
  simp only [heightPolar]
  rw [h (x + y) (Or.inr (Or.inr rfl)), h x (Or.inl rfl), h y (Or.inr (Or.inl rfl)), hq]
  ring

/-- The within-block identity required by the hh argument of
cm_images_of_grids. The source groups may vary with the curve. -/
theorem cm_sigma_grid_entries {F I : Type*} [Field F] [Algebra F L]
    {ι G : I → Type*} [∀ i, AddCommGroup (G i)]
    (log : L → L) (hm : ∀ a b : L, a ≠ 0 → b ≠ 0 → log (a * b) = log a + log b)
    (D S R d s e q : ∀ i, G i → L) (l μ : I → F) (n : I → ℕ)
    (v : ∀ i, ι i → G i) (H : ∀ i, Sym2 (ι i) → L)
    (J : Sym2 (Σ i, ι i) → L)
    (hH : ∀ i j k, H i s(j,k) =
      heightPolar (fun w => 2 * log (d i w / s i w)) (v i j) (v i k))
    (hJ : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) =
      heightPolar (fun w => 2 * log (D i w / S i w)) (v i j) (v i k))
    (hq : ∀ i j k, q i (v i j + v i k) = q i (v i j) + q i (v i k))
    (data : ∀ i j k w, w = v i j ∨ w = v i k ∨ w = v i j + v i k →
      D i w ≠ 0 ∧ S i w ≠ 0 ∧ R i w ≠ 0 ∧ d i w ≠ 0 ∧ s i w ≠ 0 ∧ e i w ≠ 0 ∧
      D i w ^ 2 = R i w * d i w ^ (2 * n i) ∧
      S i w ^ 2 = R i w * s i w ^ (2 * n i) * e i w ∧
      log (e i w) = -algebraMap F L (l i) * algebraMap F L (μ i) * q i w ^ 2) :
    ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) = algebraMap F L (n i : F) * H i s(j,k) +
      algebraMap F L (l i) * algebraMap F L (μ i) * (q i (v i j) * q i (v i k)) := by
  intro i j k
  rw [hJ, hH, map_natCast]
  exact cm_sigma_polar log hm (D i) (S i) (R i) (d i) (s i) (e i) (q i)
    _ _ (n i) _ _ (hq i j k) (data i j k)

end Q484.Signed

