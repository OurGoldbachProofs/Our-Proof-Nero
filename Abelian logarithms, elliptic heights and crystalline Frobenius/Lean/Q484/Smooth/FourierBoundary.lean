import Q484.Smooth.ShiftLetters

namespace Q484.Smooth

/-- Common exceptional columns for all shifts of size at most L.
The last interval is clipped to the actual grid. -/
def fourierBad (N B L : ℕ) {k : ℕ} : Finset (Fin k → Fin N) :=
  Finset.univ.filter fun x => ∃ j, (x j).val < (x j).val / B * B + L ∨
    min N (((x j).val / B + 1) * B) ≤ (x j).val + L

private def boxEdgeOffset {N : ℕ} (B L : ℕ) (x : Fin N) : ℕ :=
  if x.val < x.val / B * B + L then x.val - x.val / B * B
  else L + (min N ((x.val / B + 1) * B) - 1 - x.val)

private theorem boxEdgeOffset_inj {N B L : ℕ} (hB : 0 < B) (x y : Fin N)
    (hq : x.val / B = y.val / B) (ho : boxEdgeOffset B L x = boxEdgeOffset B L y) :
    x = y := by
  have htop (z : Fin N) : z.val < min N ((z.val / B + 1) * B) :=
    lt_min z.isLt ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _))
  have hx := htop x
  have hy := htop y
  have hxl := Nat.div_mul_le_self x.val B
  have hyl := Nat.div_mul_le_self y.val B
  unfold boxEdgeOffset at ho
  rw [hq] at hx hxl ho
  apply Fin.ext
  split_ifs at ho <;> omega

theorem fourierBad_card (k N B L : ℕ) (hB : 0 < B) (hBN : B ≤ N) :
    Fintype.card ↥(fourierBad N B L (k := k)) * B ≤
      Fintype.card (Fin k → Fin N) * 4 * k * L := by
  classical
  let s := fourierBad N B L (k := k)
  have hex (x : ↥s) : ∃ j, (x.val j).val < (x.val j).val / B * B + L ∨
      min N (((x.val j).val / B + 1) * B) ≤ (x.val j).val + L :=
    (Finset.mem_filter.mp x.property).2
  choose c hc using hex
  let enc : ↥s × Fin N → (Fin k → Fin N) × Fin k × Fin (N / B + 1) × Fin (2 * L) :=
    fun p => (Function.update p.1.val (c p.1) p.2, c p.1,
      ⟨(p.1.val (c p.1)).val / B, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hB).mpr
        ((Nat.div_mul_le_self _ _).trans (p.1.val (c p.1)).isLt.le))⟩,
      ⟨boxEdgeOffset B L (p.1.val (c p.1)), by
        have h := hc p.1
        have hl := Nat.div_mul_le_self (p.1.val (c p.1)).val B
        have ht := (Nat.div_lt_iff_lt_mul hB).mp
          (show (p.1.val (c p.1)).val / B < (p.1.val (c p.1)).val / B + 1 from Nat.lt_succ_self _)
        unfold boxEdgeOffset
        split <;> omega⟩)
  have he : Function.Injective enc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hr : c i = c j := congrArg (fun z => z.2.1) h
    have hq : (i.val (c i)).val / B = (j.val (c j)).val / B :=
      congrArg (fun z => z.2.2.1.val) h
    have ho : boxEdgeOffset B L (i.val (c i)) = boxEdgeOffset B L (j.val (c j)) :=
      congrArg (fun z => z.2.2.2.val) h
    have hu : Function.update i.val (c i) a = Function.update j.val (c j) b :=
      congrArg Prod.fst h
    rw [hr] at hu hq ho
    apply Prod.ext
    · apply Subtype.ext
      funext r
      by_cases hrc : r = c j
      · subst r
        exact boxEdgeOffset_inj hB _ _ hq ho
      · simpa [hrc] using congrFun hu r
    · simpa using congrFun hu (c j)
  have hcount : Fintype.card ↥s * N ≤
      Fintype.card (Fin k → Fin N) * (k * ((N / B + 1) * (2 * L))) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective enc he
  have hb : (N / B + 1) * B ≤ N + N := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hBN
  apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le hB hBN)
  calc
    _ = Fintype.card ↥s * N * B := by dsimp [s]; ring
    _ ≤ _ := Nat.mul_le_mul_right B hcount
    _ = Fintype.card (Fin k → Fin N) * k * (2 * L) * ((N / B + 1) * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

private theorem fourierCrossing {R : Type} [Fintype R] [DecidableEq R]
    {N : ℕ} {u : R → ℤ} {x : R → Fin N} (h : x ∈ crossingRows N u) :
    ∃ j, (x j).val + u j < 0 ∨ (N : ℤ) ≤ (x j).val + u j :=
  (Finset.mem_filter.mp h).2

theorem fourierBad_inside {k N B L : ℕ} [NeZero N] (hB : 0 < B)
    (u : Fin k → ℤ) (hu : ∀ j, (u j).natAbs ≤ L) (x : Fin k → Fin N)
    (hx : x ∉ fourierBad N B L) :
    x ∉ crossingRows N (-u) ∧ ∀ j, (shiftLetters N (-u) x j).val / B = (x j).val / B := by
  have hi (j : Fin k) : (x j).val / B * B + L ≤ (x j).val ∧
      (x j).val + L < min N (((x j).val / B + 1) * B) := by
    have h : ¬ ((x j).val < (x j).val / B * B + L ∨
        min N (((x j).val / B + 1) * B) ≤ (x j).val + L) :=
      fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩)
    omega
  have hc : x ∉ crossingRows N (-u) := by
    intro h
    obtain ⟨j, hj⟩ := fourierCrossing h
    rw [Pi.neg_apply] at hj
    have hlo := (hi j).1
    have hhi := (lt_min_iff.mp (hi j).2).1
    have := hu j
    omega
  refine ⟨hc, fun j => ?_⟩
  have hs := shiftLetters_inside (-u) x hc j
  rw [Pi.neg_apply] at hs
  have hlo := (hi j).1
  have hhi := (lt_min_iff.mp (hi j).2).2
  have := hu j
  have ht : (shiftLetters N (-u) x j).val < ((x j).val / B + 1) * B := by omega
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr ht))
    ((Nat.le_div_iff_mul_le hB).mpr (by omega))

end Q484.Smooth
