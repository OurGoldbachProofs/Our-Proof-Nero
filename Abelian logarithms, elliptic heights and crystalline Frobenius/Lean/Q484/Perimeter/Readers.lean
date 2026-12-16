import Mathlib

/-! Two-reader tests in the perimeter lemma, lines 5272–5286.
The copies are indexed by an arbitrary finite type. -/

namespace Q484.Perimeter

def readerLinear (i u v g : ℤ) : ℤ := g - i - v + u

def readerQuadratic (i u v g : ℤ) : ℤ := g ^ 2 - i ^ 2 - 2 * i * v + 2 * i * u

def readerLocalA (i u : ℤ) : ℤ × ℤ := (u - i, 2 * i * u - i ^ 2)
def readerLocalB (i v : ℤ) : ℤ × ℤ := (-v, -(2 * i * v))
def readerLocalX (g : ℤ) : ℤ × ℤ := (g, g ^ 2)

theorem readerLocal_decomposition (i u v g : ℤ) :
    (readerLinear i u v g, readerQuadratic i u v g) =
      readerLocalA i u + readerLocalB i v + readerLocalX g := by
  ext <;> simp [readerLocalA, readerLocalB, readerLocalX, readerLinear, readerQuadratic] <;> ring

theorem readerQuadratic_eq_square {i u v g : ℤ} (h : readerLinear i u v g = 0) :
    readerQuadratic i u v g = (g - i) ^ 2 := by
  unfold readerLinear at h
  unfold readerQuadratic
  linear_combination 2 * i * h

variable {ι : Type*} [Fintype ι]

theorem readerTests_factor (i u v g : ι → ℤ) (z : ι → ℚ) (w : ℚ)
    (hz : ∀ k, z k ≠ 0) (hw : w ≠ 0) :
    (∏ k, z k ^ readerLinear (i k) (u k) (v k) (g k)) *
      w ^ (∑ k, readerQuadratic (i k) (u k) (v k) (g k)) =
    ((∏ k, z k ^ (readerLocalA (i k) (u k)).1) *
      w ^ (∑ k, (readerLocalA (i k) (u k)).2)) *
    ((∏ k, z k ^ (readerLocalB (i k) (v k)).1) *
      w ^ (∑ k, (readerLocalB (i k) (v k)).2)) *
    ((∏ k, z k ^ (readerLocalX (g k)).1) *
      w ^ (∑ k, (readerLocalX (g k)).2)) := by
  have hl (k : ι) : z k ^ readerLinear (i k) (u k) (v k) (g k) =
      z k ^ (readerLocalA (i k) (u k)).1 * z k ^ (readerLocalB (i k) (v k)).1 *
      z k ^ (readerLocalX (g k)).1 := by
    rw [← zpow_add₀ (hz k), ← zpow_add₀ (hz k)]
    exact congrArg (fun n : ℤ => z k ^ n)
      (congrArg Prod.fst (readerLocal_decomposition (i k) (u k) (v k) (g k)))
  have hs (k : ι) : readerQuadratic (i k) (u k) (v k) (g k) =
      (readerLocalA (i k) (u k)).2 + (readerLocalB (i k) (v k)).2 +
      (readerLocalX (g k)).2 :=
    congrArg Prod.snd (readerLocal_decomposition (i k) (u k) (v k) (g k))
  simp only [hl, hs, Finset.prod_mul_distrib, Finset.sum_add_distrib, zpow_add₀ hw]
  ac_rfl

theorem readerTests_iff (i u v g : ι → ℤ) :
    ((∀ k, readerLinear (i k) (u k) (v k) (g k) = 0) ∧
      (∑ k, readerQuadratic (i k) (u k) (v k) (g k)) = 0) ↔
      g = i ∧ u = v := by
  constructor
  · rintro ⟨h, hs⟩
    have he : (∑ k, (g k - i k) ^ 2) = 0 := by
      exact (Finset.sum_congr rfl (fun k _ => (readerQuadratic_eq_square (h k)).symm)).trans hs
    have hg : g = i := by
      funext k
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset ι)) => sq_nonneg (g j - i j))).mp he k
          (Finset.mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    refine ⟨hg, ?_⟩
    funext k
    have hk := h k
    rw [hg, readerLinear] at hk
    omega
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro k
      unfold readerLinear
      ring
    · apply Finset.sum_eq_zero
      intro k _
      unfold readerQuadratic
      ring

theorem readerLinear_bound {q i u v g : ℤ}
    (hi : i ∈ Set.Icc 0 q) (hu : u ∈ Set.Icc 0 q)
    (hv : v ∈ Set.Icc 0 q) (hg : g ∈ Set.Icc 0 q) :
    |readerLinear i u v g| ≤ 2 * q := by
  simp only [Set.mem_Icc] at *
  unfold readerLinear
  rw [abs_le]
  omega

theorem readerQuadratic_bound {q i u v g : ℤ}
    (hi : i ∈ Set.Icc 0 q) (hu : u ∈ Set.Icc 0 q)
    (hv : v ∈ Set.Icc 0 q) (hg : g ∈ Set.Icc 0 q) :
    |readerQuadratic i u v g| ≤ 3 * q ^ 2 := by
  have hq := hi.1.trans hi.2
  have hm : ∀ a b : ℤ, a ∈ Set.Icc 0 q → b ∈ Set.Icc 0 q →
      0 ≤ a * b ∧ a * b ≤ q ^ 2 := by
    intro a b ha hb
    rw [sq]
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 hq⟩
  have hii := hm i i hi hi
  have hgg := hm g g hg hg
  have hiu := hm i u hi hu
  have hiv := hm i v hi hv
  unfold readerQuadratic
  rw [abs_le]
  constructor <;> linarith only [hii.1, hii.2, hgg.1, hgg.2, hiu.1, hiu.2, hiv.1, hiv.2]

theorem readerTests_bounds {q : ℕ} (i u v g : ι → Fin q) :
    (∀ k, |readerLinear (i k).val (u k).val (v k).val (g k).val| ≤ 2 * (q : ℤ)) ∧
    |∑ k, readerQuadratic (i k).val (u k).val (v k).val (g k).val| ≤
      (Fintype.card ι : ℤ) * (3 * (q : ℤ) ^ 2) := by
  have h : ∀ a : Fin q, (a.val : ℤ) ∈ Set.Icc 0 (q : ℤ) := by
    intro a
    constructor <;> omega
  refine ⟨fun k => readerLinear_bound (h _) (h _) (h _) (h _), ?_⟩
  calc
    _ ≤ ∑ k, |readerQuadratic (i k).val (u k).val (v k).val (g k).val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, 3 * (q : ℤ) ^ 2 :=
      Finset.sum_le_sum fun _ _ => readerQuadratic_bound (h _) (h _) (h _) (h _)
    _ = _ := by simp

theorem readerTestBases_bound {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (2 * (2 * q) + 1) ^ m * (2 * (m * (3 * q ^ 2)) + 1) ≤
      (5 * q) ^ m * (7 * m * q ^ 2) := by
  have hmq : 1 ≤ m * q ^ 2 := Nat.mul_pos hm (pow_pos hq _)
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (by omega) _
  · calc
      _ ≤ 2 * (m * (3 * q ^ 2)) + m * q ^ 2 := Nat.add_le_add_left hmq _
      _ = _ := by ring

end Q484.Perimeter
