import Mathlib

namespace Q484.JointCrystal

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Infinite A]

theorem curveBoxGermExtend (T : A → B →+ B) (D : AddSubgroup B) (F : A → B)
    (act : ∀ x y u, T (x+y) u = T x (T y u)) (idT : ∀ u, T 0 u = u)
    (fixT : ∀ x u, u ∈ D → T x u = u) (zero : F 0 = 0)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → F x + T x (F y) - F (x+y) ∈ D)
    (x y : A) : F x + T x (F y) - F (x+y) ∈ D := by
  by_cases hx : x = 0
  · simp [hx,zero,idT]
  by_cases hy : y = 0
  · simp [hy,zero]
  let bad : Fin 6 → A := ![0,y,-y,x-y,x+y,-(x+y)]
  have miss : ¬ Function.Surjective bad := by
    intro sur
    have h := Set.finite_range bad
    rw [Set.range_eq_univ.mpr sur] at h
    exact Set.infinite_univ h
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨r,hr⟩ := miss
  have h0 : 0 ≠ r := hr 0
  have h1 : y ≠ r := hr 1
  have h2 : -y ≠ r := hr 2
  have h3 : x-y ≠ r := hr 3
  have h4 : x+y ≠ r := hr 4
  have h5 : -(x+y) ≠ r := hr 5
  have e₁ := add y r hy h0.symm h1 (fun h => h2 (by rw [h,neg_neg]))
  have e₂ := add x (y+r) hx (fun h => h2 (by rw [eq_neg_of_add_eq_zero_left h,neg_neg]))
    (fun h => h3 (by rw [h]; abel))
    (fun h => h5 (by rw [h]; abel))
  have e₃ : F (x+y) + T (x+y) (F r) - F (x+y+r) ∈ D := by
    by_cases hxy : x+y = 0
    · simp [hxy,zero,idT]
    exact add _ _ hxy h0.symm h4 (fun h => h5 (by rw [h,neg_neg]))
  have e₄ : T x (F y + T y (F r) - F (y+r)) ∈ D := by
    rw [fixT x _ e₁]
    exact e₁
  have h := D.sub_mem (D.add_mem e₄ e₂) e₃
  rw [map_sub,map_add,act x y,add_assoc x y r] at h
  convert h using 1
  abel

end Q484.JointCrystal
