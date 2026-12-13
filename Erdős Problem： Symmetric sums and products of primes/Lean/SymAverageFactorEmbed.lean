import Mathlib
namespace Sym.Average
theorem countable_torus_embedding (ι : Type*) [Countable ι] :
    ∃ f : (ι → AddCircle (1:ℝ)) →+ (ℕ → AddCircle (1:ℝ)), Continuous f ∧ Function.Injective f := by
  classical
  letI := Encodable.ofCountable ι
  let e := Encodable.encode (α := ι)
  let f : (ι → AddCircle (1:ℝ)) →+ (ℕ → AddCircle (1:ℝ)) :=
    { toFun := fun x n => if h : ∃ i, e i = n then x h.choose else 0
      map_zero' := by funext n; split <;> rfl
      map_add' := by intro x y; funext n; simp only [Pi.add_apply]; split <;> simp }
  refine ⟨f,continuous_pi fun n => ?_,?_⟩
  · by_cases h : ∃ i, e i = n
    · simpa [f,h] using (continuous_apply h.choose : Continuous fun x : ι → AddCircle (1:ℝ) => x h.choose)
    · simp [f,h,continuous_const]
  · intro x y h
    funext i
    have ex : ∃ j, e j = e i := ⟨i,rfl⟩
    have eq : ex.choose = i := Encodable.encode_injective ex.choose_spec
    simpa [f,ex,eq] using congrFun h (e i)
#print axioms countable_torus_embedding
end Sym.Average
