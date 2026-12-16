import Mathlib

namespace Q484.Signed

variable {F : Type*} [Field F]

/- Lines 3938–3952. The geometric denominator comparison supplies a
constant error on the small subgroup. The two evaluations below use
quadraticity of both heights and additivity of the logarithm. -/
theorem iso_height_constant [CharZero F] {h hi n a z e : F}
    (hp : h = n * hi + a * z ^ 2 + e)
    (hd : 4 * h = n * (4 * hi) + a * (2 * z) ^ 2 + e) :
    e = 0 ∧ h = n * hi + a * z ^ 2 := by
  have he : e = 0 := by
    apply (mul_eq_zero.mp (show (3 : F) * e = 0 by
      linear_combination hd - 4 * hp)).resolve_left
    norm_num
  exact ⟨he, by simpa [he] using hp⟩

theorem iso_height_scale {h hi n a z m : F} (hm : m ≠ 0)
    (hp : m ^ 2 * h = n * (m ^ 2 * hi) + a * (m * z) ^ 2) :
    h = n * hi + a * z ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  rw [hp]
  ring

/- Lines 3953–3958. The pullback of η+cω has coefficients
(μ+λc,ν) in the (ωᵢ,ηᵢ) basis. The cup product gives λν=n. -/
theorem iso_slope {l μ ν c ci n : F} (hc : l * ν = n)
    (hline : ∃ t : F, (μ + l * c, ν) = (t * ci, t)) :
    l * μ + l ^ 2 * c = n * ci := by
  obtain ⟨t, ht⟩ := hline
  obtain ⟨h, rfl⟩ := Prod.mk.inj ht
  rw [← hc]
  linear_combination l * h

theorem iso_signed_pullback {h hi l μ c ci n x y : F}
    (hh : h = n * hi + l * μ * x * y)
    (hs : l * μ + l ^ 2 * c = n * ci) :
    h + c * (l * x) * (l * y) = n * (hi + ci * x * y) := by
  linear_combination hh + x * y * hs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Lines 3958–3961. U has as columns the images of the free basis.
The matrix identity is the entrywise signed pullback above. -/
theorem iso_regulator (U H Hi : Matrix ι ι F) (n : F)
    (h : U.transpose * H * U = n • Hi) :
    U.det ^ 2 * H.det = n ^ Fintype.card ι * Hi.det := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hd
  rw [← hd]
  ring

/- Lines 3876–3886. The base subfield contains the algebraic
coefficients of the pullbacks and their inverses. -/
def iso_matrix_field (K : Subfield F) (X : Matrix ι ι F) : Subfield F :=
  Subfield.closure ((K : Set F) ∪ Set.range (fun p : ι × ι => X p.1 p.2))

private theorem iso_mul_mem (K : Subfield F) {A B : Matrix ι ι F}
    (ha : ∀ i j, A i j ∈ K) (hb : ∀ i j, B i j ∈ K) :
    ∀ i j, (A * B) i j ∈ K := by
  intro i j
  rw [Matrix.mul_apply]
  exact K.sum_mem fun k _ => K.mul_mem (ha i k) (hb k j)

private theorem iso_matrix_field_le (K : Subfield F) (X Y A B : Matrix ι ι F)
    (ha : ∀ i j, A i j ∈ K) (hb : ∀ i j, B i j ∈ K)
    (he : X = A * Y * B) : iso_matrix_field K X ≤ iso_matrix_field K Y := by
  have hk : K ≤ iso_matrix_field K Y := by
    intro x hx
    exact Subfield.subset_closure (Or.inl hx)
  have hy : ∀ i j, Y i j ∈ iso_matrix_field K Y := by
    intro i j
    exact Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩)
  apply Subfield.closure_le.mpr
  rintro x (hx | ⟨⟨i, j⟩, rfl⟩)
  · exact hk hx
  · rw [he]
    exact iso_mul_mem (iso_matrix_field K Y) (A := A * Y) (B := B)
      (iso_mul_mem (iso_matrix_field K Y) (A := A) (B := Y)
        (fun i j => hk (ha i j)) hy) (fun i j => hk (hb i j)) i j

theorem iso_matrix_fields (K : Subfield F) (X Y A B A' B' : Matrix ι ι F)
    (ha : ∀ i j, A i j ∈ K) (hb : ∀ i j, B i j ∈ K)
    (ha' : ∀ i j, A' i j ∈ K) (hb' : ∀ i j, B' i j ∈ K)
    (hl : A' * A = 1) (hr : B * B' = 1) (hn : A * X = Y * B) :
    iso_matrix_field K X = iso_matrix_field K Y := by
  apply le_antisymm
  · apply iso_matrix_field_le K X Y A' B ha' hb
    rw [Matrix.mul_assoc, ← hn, ← Matrix.mul_assoc, hl, one_mul]
  · apply iso_matrix_field_le K Y X A B' ha hb'
    rw [hn, Matrix.mul_assoc, hr, mul_one]

end Q484.Signed
