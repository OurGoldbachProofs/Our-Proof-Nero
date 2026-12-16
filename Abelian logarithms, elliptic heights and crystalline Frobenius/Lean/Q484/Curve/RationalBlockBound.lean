import Q484.Curve.UnequalColumns
import Q484.Curve.UnequalQuotients

namespace Q484.Curve
open Module
noncomputable section

variable {n a : ℕ}
    (S : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℂ))
    (U : Submodule ℚ (Matrix (Fin n) (Fin a) ℂ))
    (stable : ∀ s : S, ∀ x : U, s.val * x.val ∈ U)

def rationalBlockModule : Module S U where
  smul s x := ⟨s.val * x.val, stable s x⟩
  one_smul x := Subtype.ext (Matrix.one_mul x.val)
  mul_smul s t x := Subtype.ext (Matrix.mul_assoc s.val t.val x.val)
  smul_zero s := Subtype.ext (Matrix.mul_zero s.val)
  smul_add s x y := Subtype.ext (Matrix.mul_add s.val x.val y.val)
  add_smul s t x := Subtype.ext (Matrix.add_mul s.val t.val x.val)
  zero_smul x := Subtype.ext (Matrix.zero_mul x.val)

theorem rationalBlockTower :
    letI := rationalBlockModule S U stable
    IsScalarTower ℚ S U := by
  letI := rationalBlockModule S U stable
  constructor
  intro c s x
  exact Subtype.ext (Matrix.smul_mul c s.val x.val)

theorem rationalBlockRow (j : Fin n)
    (full : Submodule.span ℂ (U : Set (Matrix (Fin n) (Fin a) ℂ)) = ⊤) :
    Submodule.span ℂ (Set.range fun x : U => x.val j) = ⊤ := by
  let p : Matrix (Fin n) (Fin a) ℂ →ₗ[ℂ] (Fin a → ℂ) :=
    { toFun x := x j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let V := Submodule.span ℂ (Set.range fun x : U => x.val j)
  have sub : Submodule.span ℂ (U : Set (Matrix (Fin n) (Fin a) ℂ)) ≤ V.comap p := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (show p x ∈ Set.range fun y : U => y.val j from ⟨⟨x,hx⟩,rfl⟩)
  rw [full] at sub
  apply top_unique
  intro y _
  exact sub (show Matrix.of (fun _ : Fin n => y) ∈
    (⊤ : Submodule ℂ (Matrix (Fin n) (Fin a) ℂ)) from Submodule.mem_top)

include stable in
theorem rationalBlockBound [FiniteDimensional ℚ S] [FiniteDimensional ℚ U]
    (j : Fin n)
    (full : Submodule.span ℂ (U : Set (Matrix (Fin n) (Fin a) ℂ)) = ⊤)
    (free : letI := rationalBlockModule S U stable
            ∃ t b : ℕ, 0 < t ∧ Nonempty (Basis (Fin b) S (Fin t → U))) :
    a * finrank ℚ S ≤ finrank ℚ U * n := by
  letI := rationalBlockModule S U stable
  letI := rationalBlockTower S U stable
  obtain ⟨t,b,ht,⟨B⟩⟩ := free
  let p : U →+ (Fin n → Fin a → ℂ) :=
    { toFun x := fun i => x.val i
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine amplified_column_bound ht B p j ?_ (rationalBlockRow U j full)
  intro s
  refine ⟨s.val j,fun x => ?_⟩
  funext k
  change (s.val * x.val) j k = (∑ i, s.val j i • x.val i) k
  simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end
end Q484.Curve
