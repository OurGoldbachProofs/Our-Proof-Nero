import Q484.Compression.LagrangeInverse
import Q484.Compression.VandBounds
import Q484.Compression.Blocks

noncomputable section
namespace Q484.Compression

variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}
  {nodes : AddChar G ℂ → Fin m → ℂ} {R δ : ℝ}

theorem rectangleColumns_norm_le (hR : 1 ≤ R) (hs : ∀ χ i, ‖nodes χ i‖ ≤ R)
    (x : G × Fin m) (y : AddChar G ℂ × Fin m) :
    ‖rectangleColumns nodes x y‖ ≤ R ^ m := by
  rw [rectangleColumns, Matrix.of_apply, norm_mul, AddChar.norm_apply, one_mul]
  exact taylorVandermonde_norm_le hR (hs y.1) x.2 y.2

def rectangleDual (nodes : AddChar G ℂ → Fin m → ℂ) :
    Matrix (AddChar G ℂ × Fin m) (G × Fin m) ℂ :=
  Matrix.of fun p q => ((p.1)⁻¹ q.1 / (Fintype.card G : ℂ)) *
    (taylorVandermonde (nodes p.1))⁻¹ p.2 q.2

variable [DecidableEq (AddChar G ℂ)]

private theorem char_sum_normalized (χ ψ : AddChar G ℂ) :
    (∑ g : G, (χ⁻¹ g / (Fintype.card G : ℂ)) * ψ g) =
      if χ = ψ then (1 : ℂ) else 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [div_mul_eq_mul_div, ← mul_apply χ⁻¹ ψ, ← Finset.sum_div]
  rw [AddChar.sum_eq_ite]
  have he : (χ⁻¹ * ψ = 0) ↔ χ = ψ := by
    change (χ⁻¹ * ψ = 1) ↔ χ = ψ
    exact inv_mul_eq_one
  simp [he, ite_div, hc]

theorem rectangleDual_mul (h : ∀ χ, Function.Injective (nodes χ)) :
    rectangleDual nodes * rectangleColumns nodes = 1 := by
  ext ⟨χ,i⟩ ⟨ψ,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [rectangleDual, rectangleColumns, Matrix.of_apply]
  have factor (a b : ℂ) :
      (∑ g : G, (χ⁻¹ g / (Fintype.card G : ℂ) * a) * (ψ g * b)) =
        (if χ = ψ then (1 : ℂ) else 0) * (a * b) := by
    rw [← char_sum_normalized, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  simp only [factor]
  by_cases he : χ = ψ
  · subst ψ
    simp only [ite_true, one_mul, ← Matrix.mul_apply]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (taylorVandermonde_det_ne_zero (h χ)))]
    simp [Matrix.one_apply]
  · simp [he]

variable [Fintype (AddChar G ℂ)] [DecidableEq G]

theorem rectangleColumns_inverse_norm_le (hR : 1 ≤ R) (hs : ∀ χ i, ‖nodes χ i‖ ≤ R)
    (hd : 0 < δ) (hsep : ∀ χ i j, i ≠ j → δ ≤ ‖nodes χ j - nodes χ i‖)
    {V : Matrix (AddChar G ℂ × Fin m) (G × Fin m) ℂ}
    (hv : rectangleColumns nodes * V = 1)
    (p : AddChar G ℂ × Fin m) (q : G × Fin m) :
    ‖V p q‖ ≤ ((R+1)^(m-1) * (δ^(m-1))⁻¹) * (m.factorial : ℝ) := by
  have h : ∀ χ, Function.Injective (nodes χ) := by
    intro χ i j hij
    by_contra ne
    have hh := hsep χ i j ne
    rw [hij, sub_self, norm_zero] at hh
    exact hd.not_ge hh
  have eq : V = rectangleDual nodes := by
    calc
      V = (rectangleDual nodes * rectangleColumns nodes) * V := by
        rw [rectangleDual_mul h, Matrix.one_mul]
      _ = rectangleDual nodes := by rw [Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [eq, rectangleDual, Matrix.of_apply, norm_mul, norm_div, AddChar.norm_apply,
    Complex.norm_natCast]
  have hc : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_self zero_le_one hc)).trans
    (sharp_inverse_bound (nodes p.1) R δ hR (hs p.1) hd (hsep p.1) p.2 q.2)

end Q484.Compression

