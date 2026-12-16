import Mathlib

namespace Q484.Arch

/- L879. Merge the final remainder into the last full interval. -/
variable {N W L R : ℕ}

def axisIndex (W : ℕ) (x : Fin N) := min (x.val / W) (N / W - 1)

def axisEnd (N W i : ℕ) := if i + 1 < N / W then (i + 1) * W else N

theorem axisIndex_lt (hw : 0 < W) (hn : W ≤ N) (x : Fin N) :
    axisIndex W x < N / W := by
  have h : 1 ≤ N / W := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn)
  unfold axisIndex
  omega

theorem axisInterval (hw : 0 < W) (hn : W ≤ N) (i : ℕ) (hi : i < N / W) :
    i * W + W ≤ axisEnd N W i ∧ axisEnd N W i ≤ N ∧
    axisEnd N W i ≤ i * W + 2 * W := by
  have hlo := (Nat.le_div_iff_mul_le hw).mp (show i + 1 ≤ N / W by omega)
  rw [Nat.add_mul, one_mul] at hlo
  unfold axisEnd
  split
  · rw [Nat.add_mul, one_mul]
    omega
  · have hhi := (Nat.div_lt_iff_lt_mul hw).mp (show N / W < i + 2 by omega)
    rw [Nat.add_mul] at hhi
    omega

theorem axisIndex_eq (hw : 0 < W) (x : Fin N) (i : ℕ) (hi : i < N / W) :
    axisIndex W x = i ↔ i * W ≤ x.val ∧ x.val < axisEnd N W i := by
  unfold axisIndex axisEnd
  rw [← Nat.le_div_iff_mul_le hw]
  split
  · rw [← Nat.div_lt_iff_lt_mul hw]
    omega
  · omega

theorem axisBounds (hw : 0 < W) (hn : W ≤ N) (x : Fin N) :
    axisIndex W x * W ≤ x.val ∧ x.val < axisEnd N W (axisIndex W x) :=
  (axisIndex_eq hw x _ (axisIndex_lt hw hn x)).mp rfl

def axisEdges (N W L : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x =>
    x.val < axisIndex W x * W + L ∨ axisEnd N W (axisIndex W x) ≤ x.val + L

private def axisOffset (a b L x : ℕ) :=
  if x < a + L then x - a else L + (b - 1 - x)

private lemma axisOffset_inj {a b x y : ℕ} (hx : a ≤ x ∧ x < b)
    (hy : a ≤ y ∧ y < b) (he : axisOffset a b L x = axisOffset a b L y) : x = y := by
  unfold axisOffset at he
  split_ifs at he <;> omega

theorem axisEdges_card (hw : 0 < W) (hn : W ≤ N) (L : ℕ) :
    (axisEdges N W L).card ≤ N / W * (2 * L) := by
  let code := fun x : Fin N => (axisIndex W x,
    axisOffset (axisIndex W x * W) (axisEnd N W (axisIndex W x)) L x.val)
  have h : (axisEdges N W L).card ≤
      ((Finset.range (N / W)) ×ˢ (Finset.range (2 * L))).card := by
    apply Finset.card_le_card_of_injOn code
    · intro x hx
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (axisIndex_lt hw hn x),
        Finset.mem_range.mpr ?_⟩
      have hb := axisBounds hw hn x
      have he := (Finset.mem_filter.mp hx).2
      dsimp only [code, axisOffset]
      split <;> omega
    intro x _ y _ he
    have hi : axisIndex W x = axisIndex W y := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    dsimp only [code] at hv
    have hx := axisBounds hw hn x
    rw [hi] at hx hv
    exact Fin.ext (axisOffset_inj hx (axisBounds hw hn y) hv)
  simpa only [Finset.card_product, Finset.card_range] using h

def axisLabel (L R : ℕ) (x : Fin N) := axisIndex (L * R ^ 40) x

def axisBad (N L R : ℕ) := axisEdges N (L * R ^ 40) L

theorem axis_partition (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) :
    (axisBad N L R).card * R ^ 40 ≤ 2 * N ∧
    (∀ x y : Fin N, axisLabel L R x = axisLabel L R y →
      x.val ≤ y.val + 3 * (L * R ^ 40)) ∧
    ∀ x : Fin N, x ∉ axisBad N L R → L ≤ x.val ∧ x.val + L < N ∧
      ∀ y : Fin N, y.val ≤ x.val + L → x.val ≤ y.val + L →
        axisLabel L R y = axisLabel L R x := by
  let W := L * R ^ 40
  have hw : 0 < W := by unfold W; positivity
  change W ≤ N at hn
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ N / W * (2 * L) * R ^ 40 := Nat.mul_le_mul_right _ (axisEdges_card hw hn L)
      _ = 2 * (N / W * W) := by unfold W; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self N W)
  · intro x y he
    change axisIndex W x = axisIndex W y at he
    have hx := axisBounds hw hn x
    rw [he] at hx
    have hy := axisBounds hw hn y
    have hi := axisInterval hw hn _ (axisIndex_lt hw hn y)
    change x.val ≤ y.val + 3 * W
    omega
  intro x hx
  change x ∉ axisEdges N W L at hx
  simp only [axisEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hi := axisIndex_lt hw hn x
  have hh := axisInterval hw hn _ hi
  refine ⟨by omega, by omega, ?_⟩
  intro y hy hy'
  exact (axisIndex_eq hw y _ hi).mpr (by omega)

end Q484.Arch
