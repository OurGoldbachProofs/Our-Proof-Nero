import Mathlib

/-! Section 6. Finite determinant search in a basis of integral intertwiners. -/
namespace Q473Plus.Effect.Isogeny

open MvPolynomial

variable {m r : ℕ}

def grid (m r : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (r : ℤ)

theorem hit_grid (p : MvPolynomial (Fin m) ℤ) (hp : p ≠ 0)
    (hd : p.totalDegree ≤ r) :
    ∃ u ∈ grid m r, eval u p ≠ 0 := by
  classical
  by_contra! h
  let S := Finset.Icc (0 : ℤ) (r : ℤ)
  have hc : S.card = r + 1 := by simp [S, Int.card_Icc]
  have he : (grid m r).filter (fun u => eval u p = 0) = grid m r :=
    Finset.filter_eq_self.mpr h
  have hg : (grid m r).card = S.card ^ m := by
    simp [grid, S, Fintype.card_piFinset]
  have hz : (((grid m r).filter (fun u => eval u p = 0)).card : ℚ≥0) /
      (S.card : ℚ≥0) ^ m ≤ (p.totalDegree : ℚ≥0) / S.card :=
    schwartz_zippel_totalDegree hp S
  rw [he, hg, Nat.cast_pow, hc, div_self (by positivity)] at hz
  have hs : (0 : ℚ≥0) < ↑(r + 1 : ℕ) := by positivity
  have hle := (le_div_iff₀ hs).mp hz
  rw [one_mul] at hle
  have : r + 1 ≤ p.totalDegree := by exact_mod_cast hle
  omega

noncomputable def pencil (T : Fin m → Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℤ) :=
  Matrix.of fun i j => ∑ k, X k * C (T k i j)

def linearCombination (T : Fin m → Matrix (Fin r) (Fin r) ℤ) (u : Fin m → ℤ) :
    Matrix (Fin r) (Fin r) ℤ :=
  ∑ k, u k • T k

theorem eval_pencil (T : Fin m → Matrix (Fin r) (Fin r) ℤ) (u : Fin m → ℤ) :
    eval u (pencil T).det = (linearCombination T u).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval u (∑ k, X k * C (T k i j)) = _
  simp only [linearCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, eval_X, eval_C]

theorem pencil_degree (T : Fin m → Matrix (Fin r) (Fin r) ℤ) :
    (pencil T).det.totalDegree ≤ r := by
  rw [Matrix.det_apply]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : Fin r, 1 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [pencil, Matrix.of_apply]
      apply (totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro k _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, totalDegree_X]
    _ = r := by simp

def determinantBound (T : Fin m → Matrix (Fin r) (Fin r) ℤ) : ℕ :=
  max 1 ((grid m r).sup fun u => (linearCombination T u).det.natAbs)

theorem bounded_witness (T : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (v : Fin m → ℤ) (hv : (linearCombination T v).det ≠ 0) :
    ∃ u ∈ grid m r, (linearCombination T u).det ≠ 0 ∧
      (linearCombination T u).det.natAbs ≤ determinantBound T := by
  have hp : (pencil T).det ≠ 0 := by
    intro h
    apply hv
    rw [← eval_pencil, h, map_zero]
  obtain ⟨u, hu, hn⟩ := hit_grid _ hp (pencil_degree T)
  rw [eval_pencil] at hn
  exact ⟨u, hu, hn, le_trans (Finset.le_sup
    (f := fun w => (linearCombination T w).det.natAbs) hu) (le_max_right _ _)⟩

theorem adjugate_intertwines (A B T : Matrix (Fin r) (Fin r) ℤ)
    (h : T * A = B * T) (hn : T.det ≠ 0) :
    T.adjugate * B = A * T.adjugate := by
  have he : T.det • (A * T.adjugate) = T.det • (T.adjugate * B) := by
    calc
      _ = (T.adjugate * T) * (A * T.adjugate) := by
        rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
      _ = T.adjugate * (T * A) * T.adjugate := by simp only [mul_assoc]
      _ = (T.adjugate * B) * (T * T.adjugate) := by rw [h]; simp only [mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, mul_smul_comm, mul_one]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i j) he.symm
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hn hij

theorem combination_intertwines (A B : Matrix (Fin r) (Fin r) ℤ)
    (T : Fin m → Matrix (Fin r) (Fin r) ℤ) (u : Fin m → ℤ)
    (h : ∀ k, T k * A = B * T k) :
    linearCombination T u * A = B * linearCombination T u := by
  unfold linearCombination
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, h k, mul_smul_comm]

/-- The search yields an integral pair, with positive scalar and both
intertwining identities for the entire order simultaneously. -/
theorem bounded_pair {ι : Type*} (A B : ι → Matrix (Fin r) (Fin r) ℤ)
    (T : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i k, T k * A i = B i * T k)
    (v : Fin m → ℤ) (hv : (linearCombination T v).det ≠ 0) :
    ∃ (a : ℕ) (X Y : Matrix (Fin r) (Fin r) ℤ), 0 < a ∧ a ≤ determinantBound T ∧
      (∀ i, X * A i = B i * X) ∧ (∀ i, Y * B i = A i * Y) ∧
      X * Y = a • (1 : Matrix (Fin r) (Fin r) ℤ) ∧ Y * X = a • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  obtain ⟨u, _, hn, hd⟩ := bounded_witness T v hv
  let X := linearCombination T u
  have hx (i : ι) : X * A i = B i * X := combination_intertwines _ _ _ _ (h i)
  refine ⟨X.det.natAbs, X, X.det.sign • X.adjugate, Int.natAbs_pos.mpr hn, hd, hx, ?_, ?_, ?_⟩
  · intro i
    rw [smul_mul_assoc, adjugate_intertwines _ _ _ (hx i) hn, mul_smul_comm]
  · rw [mul_smul_comm, Matrix.mul_adjugate, ← mul_smul, Int.sign_mul_self, natCast_zsmul]
  · rw [smul_mul_assoc, Matrix.adjugate_mul, ← mul_smul, Int.sign_mul_self, natCast_zsmul]

/-- A finite input table may involve different lattice and Hom ranks. -/
structure HomTable where
  rank : ℕ
  count : ℕ
  maps : Fin count → Matrix (Fin rank) (Fin rank) ℤ

def isogenyBound (tables : List HomTable) (g : ℕ) : ℕ :=
  ((tables.map fun t => determinantBound t.maps).foldr max 1) ^ (2 * g)

theorem table_bound {t : HomTable} {tables : List HomTable} (ht : t ∈ tables) :
    determinantBound t.maps ≤ (tables.map fun s => determinantBound s.maps).foldr max 1 := by
  induction tables with
  | nil => simp at ht
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem degree_bound {t : HomTable} {tables : List HomTable} (ht : t ∈ tables)
    {g n a degree : ℕ} (hn : n ≤ g) (ha : a ≤ determinantBound t.maps)
    (hd : degree ≤ a ^ (2 * n)) : degree ≤ isogenyBound tables g := by
  have hb := table_bound ht
  have hpos : 1 ≤ determinantBound t.maps := le_max_left _ _
  exact hd.trans ((Nat.pow_le_pow_left (ha.trans hb) _).trans
    (Nat.pow_le_pow_right (hpos.trans hb) (Nat.mul_le_mul_left 2 hn)))

/-- The additive splitting multiplied by the discriminant gives the
two inclusions used in the enumeration of intermediate lattices. -/
theorem gluing {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    (π : L →+ V) (s : V →+ L) (Δ : ℕ)
    (hs : ∀ v, π (s v) = Δ • v) (hinj : Function.Injective (fun v : V => Δ • v)) :
    (∀ x : L, ∃ u ∈ π.ker, ∃ v, Δ • x = u + s v) ∧
    (∀ v, s v ∈ π.ker → v = 0) ∧ Function.Injective s := by
  refine ⟨fun x => ⟨Δ • x - s (π x), ?_, π x, (sub_add_cancel _ _).symm⟩, ?_, ?_⟩
  · change π (Δ • x - s (π x)) = 0
    rw [map_sub, map_nsmul, hs, sub_self]
  · intro v hv
    change π (s v) = 0 at hv
    apply hinj
    simpa only [← hs, map_zero] using hv
  · intro x y hxy
    apply hinj
    change Δ • x = Δ • y
    rw [← hs, ← hs, hxy]

end Q473Plus.Effect.Isogeny
