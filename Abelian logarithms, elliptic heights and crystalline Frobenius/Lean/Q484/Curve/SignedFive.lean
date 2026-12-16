import Q484.Curve.ImaginaryFive

namespace Q484.Curve

/-- A single sign for each permutation suffices. No choice of a character is needed. -/
theorem sumZero_signed_zero (g : sumZeroFive →ₗ[ℚ] (Fin 5 → ℚ))
    (hs : ∀ p : Equiv.Perm (Fin 5),
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, g y (p i) = g x i) ∨
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, g y (p i) = -g x i))
    (c : Equiv.Perm (Fin 5))
    (hc : ∀ x y : sumZeroFive, (∀ i, y.val (c i) = x.val i) → ∀ i, g y (c i) = -g x i) :
    g = 0 := by
  let M : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => g (centeredFive j) i
  have hcenter (p : Equiv.Perm (Fin 5)) (j i : Fin 5) :
      (centeredFive (p j)).val (p i) = (centeredFive j).val i := by
    simp [centeredFive]
  have hz : ∀ i j, M i j = 0 := by
    refine imaginaryFive_zero M ?_ c (fun i j => hc _ _ (hcenter c j) i)
    intro p
    rcases hs p with hp | hp
    · exact Or.inl (fun i j => hp _ _ (hcenter p j) i)
    · exact Or.inr (fun i j => hp _ _ (hcenter p j) i)
  have hzero (j : Fin 5) : g (centeredFive j) = 0 := funext fun i => hz i j
  apply LinearMap.ext
  intro x
  have he := congrArg g (centeredFive_expand x)
  rw [← he]
  simp [map_sum, hzero]

theorem sumZero_signed_scalar (f g : sumZeroFive →ₗ[ℚ] (Fin 5 → ℚ))
    (hf : ∀ (p : Equiv.Perm (Fin 5)) (x y : sumZeroFive),
      (∀ i, y.val (p i) = x.val i) → ∀ i, f y (p i) = f x i)
    (hs : ∀ p : Equiv.Perm (Fin 5),
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, g y (p i) = g x i) ∨
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, g y (p i) = -g x i))
    (c : Equiv.Perm (Fin 5))
    (hc : ∀ x y : sumZeroFive, (∀ i, y.val (c i) = x.val i) → ∀ i, g y (c i) = -g x i) :
    ∃ a : ℚ, (∀ x : sumZeroFive, f x = a • x.val) ∧ g = 0 := by
  obtain ⟨a,ha⟩ := sumZero_commutant_scalar f hf
  exact ⟨a,ha,sumZero_signed_zero g hs c hc⟩

theorem sumZero_signed_end (f g : Module.End ℚ sumZeroFive)
    (hf : ∀ (p : Equiv.Perm (Fin 5)) (x y : sumZeroFive),
      (∀ i, y.val (p i) = x.val i) → ∀ i, (f y).val (p i) = (f x).val i)
    (hs : ∀ p : Equiv.Perm (Fin 5),
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, (g y).val (p i) = (g x).val i) ∨
      (∀ x y : sumZeroFive, (∀ i, y.val (p i) = x.val i) → ∀ i, (g y).val (p i) = -(g x).val i))
    (c : Equiv.Perm (Fin 5))
    (hc : ∀ x y : sumZeroFive, (∀ i, y.val (c i) = x.val i) →
      ∀ i, (g y).val (c i) = -(g x).val i) :
    ∃ a : ℚ, f = a • (1 : Module.End ℚ sumZeroFive) ∧ g = 0 := by
  obtain ⟨a,ha,hz⟩ := sumZero_signed_scalar (sumZeroFive.subtype.comp f)
    (sumZeroFive.subtype.comp g) hf hs c hc
  refine ⟨a, LinearMap.ext fun x => Subtype.ext (ha x), ?_⟩
  exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hz x)

end Q484.Curve
