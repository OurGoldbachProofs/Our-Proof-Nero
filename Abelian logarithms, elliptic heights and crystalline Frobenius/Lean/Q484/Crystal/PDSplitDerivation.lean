import Q484.Crystal.PDSplitSection

namespace Q484.Crystal
open TrivSqZeroExt

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A}

def splitGraph (d : Derivation R A M) : A →+* TrivSqZeroExt A M where
  toFun x := ⟨x,d x⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero d)
  map_one' := TrivSqZeroExt.ext rfl d.map_one_eq_zero
  map_add' x y := TrivSqZeroExt.ext rfl (map_add d x y)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change d (x*y) = x • d y + MulOpposite.op y • d x
      rw [op_smul_eq_smul]
      exact d.leibniz x y

theorem splitGraph_compare (h : DividedPowers I) (d : Derivation R A M)
    (hd : ∀ x ∈ I, ∀ n : ℕ, d (h.dpow (n+1) x) = h.dpow n x • d x) :
    h.IsDPMorphism (splitPD h M) (algebraMap A (TrivSqZeroExt A M)) ∧
    h.IsDPMorphism (splitPD h M) (splitGraph d) ∧
    ∀ x, splitGraph d x - algebraMap A (TrivSqZeroExt A M) x = inr (d x) := by
  refine ⟨splitPD_inl h, splitPD_section h _ (fun _ => rfl) hd, ?_⟩
  intro x
  apply TrivSqZeroExt.ext
  · exact sub_self x
  · exact sub_zero (d x)

end Q484.Crystal
