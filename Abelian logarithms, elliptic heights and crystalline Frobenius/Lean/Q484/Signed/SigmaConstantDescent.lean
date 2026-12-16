import Mathlib

namespace Q484.Signed

private theorem sigma_constant_algebraic {F K U : Type*} [Field F] [Field K] [Field U]
    [Algebra F K] [Algebra K U] [Algebra F U]
    (hF : ∀ z : F, algebraMap F U z = algebraMap K U (algebraMap F K z))
    (x : U) (c : K) (hx : Transcendental K x)
    (hc : IsAlgebraic (IntermediateField.adjoin F ({x} : Set U)) (algebraMap K U c)) :
    IsAlgebraic F c := by
  letI : IsScalarTower F K U := IsScalarTower.of_algebraMap_eq hF
  by_contra h
  have hi : AlgebraicIndependent F (fun _ : Unit => c) :=
    algebraicIndependent_unique_type_iff.mpr h
  have hj : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have ht := (hi.sumElim_comp hj).transcendental_adjoin
    (s := {Sum.inl ()}) (i := Sum.inr ()) (by simp)
  rw [Set.image_singleton] at ht
  exact ht (IntermediateField.isAlgebraic_adjoin_iff.mp hc)

theorem sigma_constant_descent {K U : Type*} [Field K] [Field U] [Algebra K U]
    (F : Subfield K) [IsAlgClosed F] [Algebra F U]
    (hF : ∀ z : F, algebraMap F U z = algebraMap K U z.val)
    (x : U) (c : K) (hx : Transcendental K x)
    (hc : IsAlgebraic (IntermediateField.adjoin F ({x} : Set U)) (algebraMap K U c)) :
    c ∈ F := by
  have ha : IsAlgebraic F c := sigma_constant_algebraic (F := ↥F) (K := K) hF x c hx hc
  have hm : c ∈ algebraicClosure F K := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F K)] at hm
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
  rw [← ha]
  exact a.property

end Q484.Signed


