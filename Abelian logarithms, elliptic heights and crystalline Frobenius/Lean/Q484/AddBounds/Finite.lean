import Q484.AddBounds.Almost
import Q484.AddBounds.UnitEval

/-! §3.2. A single bound at the base place controls every extension
and every polynomial representative on all normalized affine charts. -/

noncomputable section
namespace Q484.AddBounds
open NumberField Filter
universe u

variable {K α ι : Type*} [Field K] [NumberField K] [Finite α]
    (p : α → MvPolynomial ι K)

private def coefficientValues (v : FinitePlace K) :
    Option (Σ a : α, ↥(p a).support) → ℝ
  | none => 1
  | some ⟨a, d⟩ => v ((p a).coeff d.val)

def finiteEvalBound (v : FinitePlace K) : ℝ := by
  classical
  letI := Fintype.ofFinite α
  exact Finset.univ.sup' Finset.univ_nonempty (coefficientValues p v)

theorem finiteEvalBound_spec (v : FinitePlace K) :
    1 ≤ finiteEvalBound p v ∧
    ∀ a, ∀ d ∈ (p a).support, v ((p a).coeff d) ≤ finiteEvalBound p v := by
  classical
  letI := Fintype.ofFinite α
  constructor
  · exact Finset.le_sup' (coefficientValues p v) (Finset.mem_univ none)
  · intro a d hd
    exact Finset.le_sup' (coefficientValues p v)
      (Finset.mem_univ (some ⟨a, ⟨d, hd⟩⟩))

theorem almost_finiteEvalBound :
    ∀ᶠ v : FinitePlace K in cofinite, finiteEvalBound p v = 1 := by
  classical
  filter_upwards [almost_coeff_le_one p] with v hv
  refine le_antisymm ?_ (finiteEvalBound_spec p v).1
  unfold finiteEvalBound
  apply Finset.sup'_le
  rintro (_ | ⟨a, d⟩) _
  · exact le_rfl
  · exact hv a d.val d.property

theorem finite_eval_le (v : FinitePlace K)
    (L : Type u) [NormedField L] [IsUltrametricDist L] [Algebra K L]
    (extending : ∀ z : K, ‖algebraMap K L z‖ = v z)
    (a : α) (x : ι → L) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖MvPolynomial.aeval x (p a)‖ ≤ finiteEvalBound p v := by
  obtain ⟨h₁, h₂⟩ := finiteEvalBound_spec p v
  apply bounded_eval (p a) x _ (zero_le_one.trans h₁) _ hx
  intro d hd
  rw [extending]
  exact h₂ a d hd

theorem finite_eval_bound (v : FinitePlace K) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (L : Type u) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) →
        ∀ a (x : ι → L), (∀ i, ‖x i‖ ≤ 1) → ‖MvPolynomial.aeval x (p a)‖ ≤ B :=
  ⟨finiteEvalBound p v, (finiteEvalBound_spec p v).1, fun L _ _ _ => finite_eval_le p v L⟩

theorem almost_finite_eval :
    ∀ᶠ v : FinitePlace K in cofinite,
      ∀ (L : Type u) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) →
        ∀ a (x : ι → L), (∀ i, ‖x i‖ ≤ 1) → ‖MvPolynomial.aeval x (p a)‖ ≤ 1 := by
  filter_upwards [almost_finiteEvalBound p] with v hv
  intro L _ _ _ extending a x hx
  exact (finite_eval_le p v L extending a x hx).trans_eq hv

end Q484.AddBounds
