import Mathlib

namespace Q473Plus.Effect.Coleman
variable {R : Type*} [NormedRing R] [StarRing R]

theorem rosati_cs (T : R →+ ℝ) (inv : ∀ x, T (star x) = T x)
    (sq : ∀ x, ‖x‖^2 = T (star x * x)) (x y : R) :
    |T (star x * y)| ≤ ‖x‖ * ‖y‖ := by
  have upper (z : R) : T (star x * z) ≤ ‖x‖ * ‖z‖ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x z) 2
    have sym : T (star z * x) = T (star x * z) := by
      simpa only [star_mul,star_star] using inv (star x * z)
    rw [sq (x+z),star_add,add_mul,mul_add,mul_add,map_add,map_add,map_add,
      ← sq x,← sq z,sym] at h
    nlinarith
  refine abs_le.mpr ⟨?_,upper y⟩
  have h := upper (-y)
  rw [mul_neg,map_neg,norm_neg] at h
  linarith

def rosatiAdj (L : Subring R) (hs : ∀ x ∈ L, star x ∈ L) : L →+ L where
  toFun x := ⟨star x.val,hs _ x.property⟩
  map_zero' := Subtype.ext (star_zero R)
  map_add' x y := Subtype.ext (star_add x.val y.val)

def rosatiForm (L : Subring R) (hs : ∀ x ∈ L, star x ∈ L) (tr : L →+ ℤ) :
    L →+ L →+ ℤ where
  toFun x :=
    { toFun := fun y => tr (rosatiAdj L hs x * y)
      map_zero' := by rw [mul_zero,map_zero]
      map_add' := by intro y z; rw [mul_add,map_add] }
  map_zero' := by ext y; change tr (rosatiAdj L hs 0 * y) = 0; rw [map_zero,zero_mul,map_zero]
  map_add' := by
    intro x y
    ext z
    change tr (rosatiAdj L hs (x+y) * z) =
      tr (rosatiAdj L hs x * z) + tr (rosatiAdj L hs y * z)
    rw [map_add,add_mul,map_add]

theorem rosati_data (L : Subring R) (hs : ∀ x ∈ L, star x ∈ L)
    (T : R →+ ℝ) (inv : ∀ x, T (star x) = T x) (sq : ∀ x, ‖x‖^2 = T (star x * x))
    (tr : L →+ ℤ) (restriction : ∀ x : L, T x.val = (tr x : ℝ)) :
    (∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n) ∧
    (∀ x, rosatiForm L hs tr x x = 0 → x = 0) ∧
    (∀ x y, |(rosatiForm L hs tr x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) ∧
    (∀ x, tr (x * rosatiAdj L hs x) = 0 → x = 0) := by
  have diag (x : L) : ‖x.val‖^2 = (rosatiForm L hs tr x x : ℝ) :=
    (sq x.val).trans (restriction (rosatiAdj L hs x * x))
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    let y : L := ⟨x,hx⟩
    refine ⟨(rosatiForm L hs tr y y).natAbs,?_⟩
    change ‖y.val‖^2 = _
    rw [diag y]
    have h : 0 ≤ (rosatiForm L hs tr y y : ℝ) := (diag y) ▸ sq_nonneg _
    have hi : 0 ≤ rosatiForm L hs tr y y := by exact_mod_cast h
    have he := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hi)
    simpa only [Int.cast_natCast] using he.symm
  · intro x hx
    have h := diag x
    rw [hx,Int.cast_zero] at h
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  · intro x y
    rw [show (rosatiForm L hs tr x y : ℝ) = T (star x.val * y.val) from
      (restriction (rosatiAdj L hs x * y)).symm]
    exact rosati_cs T inv sq _ _
  · intro x hx
    have h := sq (star x.val)
    rw [star_star,show T (x.val * star x.val) = (tr (x * rosatiAdj L hs x) : ℝ) from
      restriction (x * rosatiAdj L hs x),hx,Int.cast_zero] at h
    exact Subtype.ext (star_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h)))

end Q473Plus.Effect.Coleman
