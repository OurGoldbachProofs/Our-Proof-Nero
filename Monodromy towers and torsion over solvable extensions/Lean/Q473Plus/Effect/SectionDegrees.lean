import Q473Plus.Effect.SectionCoordinates
namespace Q473Plus.Effect
open scoped Pointwise
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {a b m n : ℕ} {I J : Type}
    (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0))
    (mul : ∀ d e, L d * L e ≤ L (d+e))

include unit mul in
theorem section_product {α : Type} (t : Finset α) (u : α → R) (d : ℤ × ℤ)
    (mem : ∀ i, u i ∈ L d) : (∏ i ∈ t, u i) ∈ L (t.card • d) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.card_empty,zero_smul]; exact unit
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,succ_nsmul,add_comm]
    exact mul _ _ (Submodule.mul_mem_mul (mem i) ih)

include unit mul in
theorem section_ranges (F : (Fin m → K) →ₗ[K] R)
    (rangeF : LinearMap.range F = L ((b:ℤ)*a,0))
    (P : Fin n → R) (p : ∀ i, P i ∈ L (b,0))
    (s : R) (hs : s ∈ L (-1,a))
    (H : I → R) (h : ∀ i, H i ∈ L (1,0))
    (T : J → R) (t : ∀ j, T j ∈ L (b,-1)) :
    (∀ w : Fin a → Fin n, (∏ i, P (w i)) ∈ LinearMap.range F) ∧
    (∀ i j, s * (H i * T j ^ a) ∈ LinearMap.range F) := by
  rw [rangeF]
  constructor
  · intro w
    have hw := section_product L unit mul Finset.univ (P ∘ w) (b,0) (fun i => p (w i))
    rw [Finset.card_univ,Fintype.card_fin,show a • ((b:ℤ),(0:ℤ)) = ((b:ℤ)*a,0) by
      ext <;> simp [mul_comm]] at hw
    exact hw
  · intro i j
    have ht := section_product L unit mul (Finset.univ : Finset (Fin a)) (fun _ => T j)
      (b,-1) (fun _ => t j)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
    have e := mul _ _ (Submodule.mul_mem_mul hs
      (mul _ _ (Submodule.mul_mem_mul (h i) ht)))
    rw [show ((-1:ℤ),(a:ℤ)) + ((1,0) + a • ((b:ℤ),(-1:ℤ))) = ((b:ℤ)*a,0) by
      ext <;> simp; ring] at e
    exact e
end Q473Plus.Effect
