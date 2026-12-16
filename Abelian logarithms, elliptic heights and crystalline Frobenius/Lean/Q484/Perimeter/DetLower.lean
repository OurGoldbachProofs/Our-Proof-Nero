import Mathlib

/-! Appendix B, lines 5306–5320. Expand in rows and keep a common
integer factor throughout, including when the exponent difference is negative. -/

namespace Q484.Perimeter

open Matrix

variable {d B E : ℕ}

/-- The selected rows have a right inverse given by the corresponding
columns of the inverse mixed matrix. -/
private theorem selected_rows_le_rank (C M : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset (Fin d)) (h : ∀ i ∈ s, M i = C i) (hne : M.det ≠ 0) :
    s.card ≤ C.rank := by
  let e : ↥s → Fin d := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hs : C.submatrix e id = M.submatrix e id := by
    ext i j
    exact congrFun (h i.val i.property).symm j
  have hi : C.submatrix e id * (M⁻¹).submatrix id e = 1 := by
    rw [hs, ← Matrix.submatrix_mul M M⁻¹ e id e Function.bijective_id,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hne), Matrix.submatrix_one e he]
  have hr := (Matrix.rank_mul_le_left (C.submatrix e id) ((M⁻¹).submatrix id e)).trans
    (Matrix.rank_submatrix_le C e id)
  rwa [hi, Matrix.rank_one, Fintype.card_coe] at hr

/-- Clear the denominators in the selected rows, then pull the common
divisor out of the remaining rows. -/
private theorem mixed_integral (M : Matrix (Fin d) (Fin d) ℝ) (s : Finset (Fin d))
    (hC : ∀ i ∈ s, ∀ j, ∃ a : ℤ, (2 : ℝ)^B * M i j = a)
    (hG : ∀ i ∉ s, ∀ j, ∃ a : ℤ, M i j = (2 : ℝ)^(4*E) * a) :
    ∃ z : ℤ, ((2 : ℝ)^B)^s.card * M.det = ((2 : ℝ)^(4*E))^(d-s.card) * z := by
  let u := fun i : Fin d => if i ∈ s then (2 : ℝ)^B else 1
  let v := fun i : Fin d => if i ∉ s then (2 : ℝ)^(4*E) else 1
  have he (i j : Fin d) : ∃ a : ℤ, u i * M i j = v i * a := by
    by_cases hi : i ∈ s
    · simpa [u,v,hi] using hC i hi j
    · simpa [u,v,hi] using hG i hi j
  choose a ha using he
  let Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of a
  have hm : Matrix.of (fun i j => u i * M i j) =
      Matrix.of (fun i j => v i * (Z.map (Int.castRingHom ℝ)) i j) := by
    ext i j
    exact ha i j
  have hu : ∏ i, u i = ((2 : ℝ)^B)^s.card := by
    unfold u
    rw [← Finset.prod_filter]
    have hs : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [hs, Finset.prod_const]
  have hv : ∏ i, v i = ((2 : ℝ)^(4*E))^(d-s.card) := by
    unfold v
    rw [← Finset.prod_filter]
    have hs : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
    rw [hs, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hz : (Z.det : ℝ) = (Z.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det Z
  refine ⟨Z.det, ?_⟩
  rw [← hu, ← hv, hz, ← Matrix.det_mul_column u M,
    ← Matrix.det_mul_column v (Z.map (Int.castRingHom ℝ)), hm]

/-- The determinant after clearing exactly rank(C) dyadic denominators
is an integral multiple of the required power of two. -/
theorem det_lower_integral (C G : Matrix (Fin d) (Fin d) ℝ)
    (hC : ∀ i j, ∃ a : ℤ, (2 : ℝ)^B * C i j = a)
    (hG : ∀ i j, ∃ a : ℤ, G i j = (2 : ℝ)^(4*E) * a) :
    ∃ z : ℤ, (2 : ℝ)^(B*C.rank) * (C+G).det =
      (2 : ℝ)^(4*E*(d-C.rank)) * z := by
  let M := fun s : Finset (Fin d) =>
    Matrix.of (s.piecewise (fun i => C i) (fun i => G i))
  have hsum : (C + G).det = ∑ s : Finset (Fin d), (M s).det :=
    (Matrix.detRowAlternating (n := Fin d) (R := ℝ)).map_add_univ
      (fun i => C i) (fun i => G i)
  have hr : C.rank ≤ d := C.rank_le_width
  have he (s : Finset (Fin d)) : ∃ z : ℤ, ((2 : ℝ)^B)^C.rank * (M s).det =
      ((2 : ℝ)^(4*E))^(d-C.rank) * z := by
    by_cases hn : (M s).det = 0
    · exact ⟨0, by simp [hn]⟩
    have hc (i) (hi : i ∈ s) : M s i = C i := by
      change s.piecewise (fun i => C i) (fun i => G i) i = C i
      simp only [Finset.piecewise, ite_eq_left hi]
    have hg (i) (hi : i ∉ s) : M s i = G i := by
      change s.piecewise (fun i => C i) (fun i => G i) i = G i
      simp only [Finset.piecewise, ite_eq_right hi]
    have hk := selected_rows_le_rank C (M s) s hc hn
    obtain ⟨z,hz⟩ := mixed_integral (B := B) (E := E) (M s) s
      (fun i hi j => by rw [hc i hi]; exact hC i j)
      (fun i hi j => by rw [hg i hi]; exact hG i j)
    refine ⟨((2 : ℤ)^B)^(C.rank-s.card) * ((2 : ℤ)^(4*E))^(C.rank-s.card) * z, ?_⟩
    have hd : d-s.card = d-C.rank + (C.rank-s.card) := by omega
    calc
      _ = ((2 : ℝ)^B)^(C.rank-s.card) * (((2 : ℝ)^B)^s.card * (M s).det) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      _ = _ := by
        rw [hz, hd, pow_add]
        push_cast
        ring
  choose z hz using he
  refine ⟨∑ s, z s, ?_⟩
  rw [pow_mul (2 : ℝ) B C.rank, pow_mul (2 : ℝ) (4*E) (d-C.rank), hsum,
    Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => hz s

theorem det_lower (C G : Matrix (Fin d) (Fin d) ℝ)
    (hC : ∀ i j, ∃ a : ℤ, (2 : ℝ)^B * C i j = a)
    (hG : ∀ i j, ∃ a : ℤ, G i j = (2 : ℝ)^(4*E) * a)
    (hne : (C+G).det ≠ 0) :
    (2 : ℝ)^(4*E*(d-C.rank)) ≤ |(C+G).det| * (2 : ℝ)^(B*C.rank) := by
  obtain ⟨z,hz⟩ := det_lower_integral C G hC hG
  have hn : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, mul_zero] at hz
    exact mul_ne_zero (by positivity) hne hz
  have hi : (1 : ℤ) ≤ |z| := by
    have := abs_pos.mpr hn
    omega
  have ha : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hi
  have he := congrArg abs hz
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^(B*C.rank)),
    abs_of_pos (by positivity : 0 < (2 : ℝ)^(4*E*(d-C.rank)))] at he
  rw [mul_comm |(C+G).det| ((2 : ℝ)^(B*C.rank)), he]
  exact le_mul_of_one_le_right (by positivity) ha

end Q484.Perimeter
