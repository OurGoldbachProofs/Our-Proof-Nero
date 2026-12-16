import Q484.Crystal.SliceEquations
import Q484.Crystal.SliceLinear
import Q484.Crystal.SliceMatrix

namespace Q484.Crystal

variable {R : Type*} [CommRing R]
open SliceLinear

set_option maxHeartbeats 800000

theorem sliceDifferential_three (I : Ideal R) (W T : WeierstrassCurve R)
    (l : Fin 5) (n : ℕ) (hn : 0 < n) (x y : Fin 5 → R)
    (_hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hxy : ∀ i, x i - y i ∈ I^n) :
    sliceEquations W T l x 3 - sliceEquations W T l y 3 -
      (sliceMatrix W T l).mulVec (x-y) 3 ∈ I^(n+1) := by
  have hr := coord I 1
  have ht := coord I 3
  have hs := coord I 2
  have h₁ := (SliceLinear.const I W.a₄).sub (hs.mul (SliceLinear.const I W.a₃))
  have h₂ := h₁.add (((SliceLinear.const I 2).mul hr).mul (SliceLinear.const I W.a₂))
  have h₃ := h₂.sub ((ht.add (hr.mul hs)).mul (SliceLinear.const I W.a₁))
  have h₄ := h₃.add ((SliceLinear.const I 3).mul (hr.pow 2))
  have h := h₄.sub (((SliceLinear.const I 2).mul hs).mul ht)
  have hu := ((SliceLinear.const I 1).add (coord I 0)).pow 4
  have hz := (SliceLinear.const I (if l = 3 then 1 else 0)).mul (coord I 4)
  have e := (h.sub (hu.mul ((SliceLinear.const I T.a₄).add hz))) n hn y (x-y) hy hxy
  rw [show y + (x-y) = x by abel] at e
  rw [sliceMatrix_mulVec_three]
  convert e using 1
  by_cases hl : l = 3 <;> simp [sliceEquations, hl, smul_eq_mul] <;> ring

theorem sliceDifferential_four (I : Ideal R) (W T : WeierstrassCurve R)
    (l : Fin 5) (n : ℕ) (hn : 0 < n) (x y : Fin 5 → R)
    (_hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hxy : ∀ i, x i - y i ∈ I^n) :
    sliceEquations W T l x 4 - sliceEquations W T l y 4 -
      (sliceMatrix W T l).mulVec (x-y) 4 ∈ I^(n+1) := by
  have hr := coord I 1
  have ht := coord I 3
  have h₁ := (SliceLinear.const I W.a₆).add (hr.mul (SliceLinear.const I W.a₄))
  have h₂ := h₁.add ((hr.pow 2).mul (SliceLinear.const I W.a₂))
  have h₃ := (h₂.add (hr.pow 3)).sub (ht.mul (SliceLinear.const I W.a₃))
  have h := (h₃.sub (ht.pow 2)).sub ((hr.mul ht).mul (SliceLinear.const I W.a₁))
  have hu := ((SliceLinear.const I 1).add (coord I 0)).pow 6
  have hz := (SliceLinear.const I (if l = 4 then 1 else 0)).mul (coord I 4)
  have e := (h.sub (hu.mul ((SliceLinear.const I T.a₆).add hz))) n hn y (x-y) hy hxy
  rw [show y + (x-y) = x by abel] at e
  rw [sliceMatrix_mulVec_four]
  convert e using 1
  by_cases hl : l = 4 <;> simp [sliceEquations, hl, smul_eq_mul] <;> ring

end Q484.Crystal
