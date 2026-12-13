import GapsBase
import GapsFixedPattern
namespace Gaps.Fixed

theorem rank_of_sep {k : ℕ} {R : ℝ} {d : Fin k → ℕ} (hR : 1 < R)
    (h : Separated R d) : ∃ π : Equiv.Perm (Fin k), HasOrder d π := by
  have inj : Function.Injective d := by
    intro i j he
    by_contra hn
    have lb := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (d j)) hR.le
    have result := h i j hn
    rw [he] at result
    exact (not_lt.mpr lb) (result.elim id id)
  let S := Finset.univ.image d
  have size : S.card = k := by
    simp [S, Finset.card_image_of_injective _ inj]
  let e : Fin k ≃o ↥S := S.orderIsoOfFin size
  let p (i : Fin k) : Fin k := e.symm ⟨d i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have pinj : Function.Injective p := by
    intro i j he
    exact inj (congrArg Subtype.val (e.symm.injective he))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj),?_⟩
  intro i j
  change d i < d j ↔ p i < p j
  unfold p
  rw [e.symm.lt_iff_lt]
  rfl

theorem sep_orient {k : ℕ} {R : ℝ} {d d' : Fin k → ℕ} (rev : Bool)
    (eq : ∀ i, d' (orient rev i) = d i) (h : Separated R d) : Separated R d' := by
  have invol (i : Fin k) : orient rev (orient rev i) = i := by cases rev <;> simp [orient]
  intro i j hn
  have ne : orient rev i ≠ orient rev j := by
    intro he
    exact hn (by simpa only [invol] using congrArg (orient rev) he)
  simpa only [← eq,invol] using h _ _ ne
#print axioms rank_of_sep
#print axioms sep_orient
end Gaps.Fixed
