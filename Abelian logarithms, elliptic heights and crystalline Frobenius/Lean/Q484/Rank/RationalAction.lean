import Q484.Rank.EndRing

namespace Q484.Rank
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (i : G →+ H) (S : Subring (AddMonoid.End H))

/-- Pull back the endomorphism action along an injective map with stable image. -/
def stablePointModule (stable : ∀ s : S, ∀ x : G, ∃ y : G, i y = s.val (i x))
    (hi : Function.Injective i) : Module S G :=
  let act : S → G → G := fun s x => (stable s x).choose
  have h : ∀ s x, i (act s x) = s.val (i x) := fun s x => (stable s x).choose_spec
  { smul := act
    one_smul := by
      intro x
      apply hi
      exact h 1 x
    mul_smul := by
      intro s t x
      apply hi
      change i (act (s*t) x) = i (act s (act t x))
      rw [h, h, h]
      <;> rfl
    smul_zero := by
      intro s
      apply hi
      change i (act s 0) = i 0
      rw [h, map_zero, map_zero]
    smul_add := by
      intro s x y
      apply hi
      change i (act s (x+y)) = i (act s x + act s y)
      simp only [h, map_add]
    add_smul := by
      intro s t x
      apply hi
      change i (act (s+t) x) = i (act s x + act t x)
      rw [h, map_add, h, h]
      <;> rfl
    zero_smul := by
      intro x
      apply hi
      change i (act 0 x) = i 0
      rw [h, map_zero]
      <;> rfl }
end

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]

theorem rationalPoint_stable (s : endRing A K) (x : A.points) :
    ∃ y : A.points, A.extend K y = s.val (A.extend K x) := by
  obtain ⟨f, _, hf⟩ := s.property
  refine ⟨Additive.ofMul (x.toMul ≫ f), ?_⟩
  rw [hf]
  change Additive.ofMul (fieldPointArrow ℚ K ≫ x.toMul ≫ f) =
    Additive.ofMul ((fieldPointArrow ℚ K ≫ x.toMul) ≫ f)
  rw [Category.assoc]

def rationalPointModule : Module (endRing A K) A.points :=
  stablePointModule (A.extend K) (endRing A K) (rationalPoint_stable A K)
    (A.extend_injective K)

theorem extend_rationalPoint_smul (s : endRing A K) (x : A.points) :
    letI := rationalPointModule A K
    A.extend K (s • x) = s.val (A.extend K x) :=
  (rationalPoint_stable A K s x).choose_spec

end
end Q484.Rank
