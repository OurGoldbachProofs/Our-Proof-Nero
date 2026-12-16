import Q484.Crystal.SliceMatrix
import Q484.Crystal.SliceLinear
import Q484.Crystal.SliceEquations

namespace Q484.Crystal
open SliceLinear
variable {R : Type*} [CommRing R]

private theorem sliceFlag (I : Ideal R) (l i : Fin 5) :
    SliceLinear I (fun v => if l = i then v 4 else 0)
      (if l = i then LinearMap.proj 4 else 0) := by
  by_cases e : l = i
  · simpa [e] using coord I 4
  · simpa [e] using const I 0

theorem sliceDifferential_zero (I : Ideal R) (W T : WeierstrassCurve R) (l : Fin 5)
    (n : ℕ) (hn : 0 < n) (x y : Fin 5 → R) (_hx : ∀ i, x i ∈ I)
    (hy : ∀ i, y i ∈ I) (hxy : ∀ i, x i - y i ∈ I^n) :
    sliceEquations W T l x 0 - sliceEquations W T l y 0 -
      (sliceMatrix W T l).mulVec (x-y) 0 ∈ I^(n+1) := by
  have u := (const I 1).add (coord I 0)
  have p := ((const I W.a₁).add ((const I 2).mul (coord I 2))).sub
    ((u).mul ((const I T.a₁).add (sliceFlag I l 0)))
  have e := p n hn y (x-y) hy hxy
  rw [show y + (x-y) = x by abel] at e
  rw [sliceMatrix_mulVec_zero]
  by_cases hl : l = 0 <;>
    simp [sliceEquations, hl, smul_eq_mul] at e ⊢ <;>
    convert e using 1 <;> ring

theorem sliceDifferential_one (I : Ideal R) (W T : WeierstrassCurve R) (l : Fin 5)
    (n : ℕ) (hn : 0 < n) (x y : Fin 5 → R) (_hx : ∀ i, x i ∈ I)
    (hy : ∀ i, y i ∈ I) (hxy : ∀ i, x i - y i ∈ I^n) :
    sliceEquations W T l x 1 - sliceEquations W T l y 1 -
      (sliceMatrix W T l).mulVec (x-y) 1 ∈ I^(n+1) := by
  have u := (const I 1).add (coord I 0)
  have p := ((((const I W.a₂).sub ((coord I 2).mul (const I W.a₁))).add ((const I 3).mul (coord I 1))).sub ((coord I 2).pow 2)).sub
    ((u.pow 2).mul ((const I T.a₂).add (sliceFlag I l 1)))
  have e := p n hn y (x-y) hy hxy
  rw [show y + (x-y) = x by abel] at e
  rw [sliceMatrix_mulVec_one]
  by_cases hl : l = 1 <;>
    simp [sliceEquations, hl, smul_eq_mul] at e ⊢ <;>
    convert e using 1 <;> ring

theorem sliceDifferential_two (I : Ideal R) (W T : WeierstrassCurve R) (l : Fin 5)
    (n : ℕ) (hn : 0 < n) (x y : Fin 5 → R) (_hx : ∀ i, x i ∈ I)
    (hy : ∀ i, y i ∈ I) (hxy : ∀ i, x i - y i ∈ I^n) :
    sliceEquations W T l x 2 - sliceEquations W T l y 2 -
      (sliceMatrix W T l).mulVec (x-y) 2 ∈ I^(n+1) := by
  have u := (const I 1).add (coord I 0)
  have p := (((const I W.a₃).add ((coord I 1).mul (const I W.a₁))).add ((const I 2).mul (coord I 3))).sub
    ((u.pow 3).mul ((const I T.a₃).add (sliceFlag I l 2)))
  have e := p n hn y (x-y) hy hxy
  rw [show y + (x-y) = x by abel] at e
  rw [sliceMatrix_mulVec_two]
  by_cases hl : l = 2 <;>
    simp [sliceEquations, hl, smul_eq_mul] at e ⊢ <;>
    convert e using 1 <;> ring

end Q484.Crystal
