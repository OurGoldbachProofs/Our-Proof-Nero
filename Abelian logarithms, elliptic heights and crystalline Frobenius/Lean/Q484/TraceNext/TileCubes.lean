import Q484.Compression.DistinctTiles

namespace Q484.TraceNext
open Q484.Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual retained positions in the padded rectangles are disjoint
translates of the N-cube. The translation is fixed for each cube. -/
theorem tileCubes (N d : ℕ) (q : ι → ℕ) (a : ι) (hq : ∀ i, 0 < q i) :
    ∃ shift : Fin d → ι → ℤ,
      (∀ u x i, distinctFrequency N q a (tileEquiv N d q hq (u,x)).val i =
        (N:ℤ) * shift u i + ((x i).val:ℤ)) ∧
      Function.Injective (fun p : Fin d × (ι → Fin N) =>
        fun i => (N:ℤ) * shift p.1 i + ((p.2 i).val:ℤ)) := by
  let Q := ∏ i, q i
  let r := tileRows d Q
  have hcov : d ≤ r * Q := tileRows_cover d Q (Finset.prod_pos fun i _ => hq i)
  let cell (u : Fin d) : Fin r × Fin Q := finProdFinEquiv.symm (Fin.castLE hcov u)
  let shift (u : Fin d) (i : ι) : ℤ :=
    distinctTileBase q a (cell u).1 i + (((tileNumber q).symm (cell u).2 i).val:ℤ)
  have he (u : Fin d) (x : ι → Fin N) (i : ι) :
      distinctFrequency N q a (tileEquiv N d q hq (u,x)).val i =
        (N:ℤ) * shift u i + ((x i).val:ℤ) := by
    change (N:ℤ) * distinctTileBase q a (cell u).1 i +
      (((x i).val + N * ((tileNumber q).symm (cell u).2 i).val : ℕ) : ℤ) = _
    unfold shift
    push_cast
    ring
  refine ⟨shift,he,?_⟩
  intro p p' h
  apply (tileEquiv N d q hq).injective
  apply Subtype.ext
  apply distinctFrequency_injective N q a
  funext i
  rw [he,he]
  exact congrFun h i

/-- The same frequency bound covers every position of the possibly
incomplete last rectangle, not only the selected cubes. -/
theorem tileExtent {d m : ℕ} (N : ℕ) (q : ι → ℕ) (a : ι) (hq : ∀ i, 0 < q i)
    (hd : 0 < d) (hQ : (∏ i, q i) ≤ d) (hm : d ≤ m) :
    tileRows d (∏ i, q i) ≤ m ∧
    ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ 2*m*N := by
  let Q := ∏ i, q i
  let r := tileRows d Q
  have hpos : 0 < Q := Finset.prod_pos fun i _ => hq i
  have hr : 0 < r := by
    have hh : d ≤ r * Q := tileRows_cover d Q hpos
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hh
    omega
  have hrQ : r * Q ≤ d + Q - 1 := Nat.div_mul_le_self _ _
  constructor
  · by_contra! h
    have hlt : m * Q < d := tileRows_minimal d Q m h
    exact (not_lt.mpr (hm.trans (Nat.le_mul_of_pos_right m hpos))) hlt
  intro i
  have hqi : q i ≤ Q := by
    unfold Q
    rw [← Finset.mul_prod_erase _ q (Finset.mem_univ i)]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ => hq j)
  have hi : (if i = a then r else 1) ≤ r := by split <;> omega
  have ht : r * Q ≤ 2*m := by change Q ≤ d at hQ; omega
  rw [mul_comm N,← mul_assoc]
  exact Nat.mul_le_mul_right N ((Nat.mul_le_mul hi hqi).trans ht)

end Q484.TraceNext


