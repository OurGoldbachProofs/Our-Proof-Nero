import Q473Plus.Effect.ProjectiveForms
import Q473Plus.Effect.GeneralEquiv

namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes Module

inductive ProjectiveSections (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  | ofCharts {n m r s : ℕ}
    (z : Fin n → K)
    (hz : IsTranscendenceBasis k z) (hm : 0 < m)
    (sections : Option (Fin n) → K) (hne : sections none ≠ 0)
    (ratios : ∀ i, z i = sections (some i) / sections none)
    (x : Fin r → K) (hx : ∃ i, x i ≠ 0)
    (u v : Fin r → Fin s → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i))
    (forms : ∀ b : Basis (Fin n) K (KaehlerDifferential k K),
      (∀ i, KaehlerDifferential.D k K (z i) = b i) →
      ∀ i j, x i ≠ 0 → v i j ≠ 0 →
      ∃ (t : Fin n → K) (a : Option (Fin n) → K),
        (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        (∀ l, a l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        (∀ l, sections l = a l *
          (Matrix.of fun h q => b.repr (KaehlerDifferential.D k K (t q)) h).det ^ m)) :
      ProjectiveSections k K

variable {k K Ω : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

theorem ProjectiveSections.general (h : ProjectiveSections k K)
    (fg : (⊤ : IntermediateField k K).FG) : GeneralType k K := by
  cases h with
  | ofCharts z hz hm sections hne ratios x hx u v cover reg forms =>
    exact general_projective fg z hz hm sections hne ratios x hx u v cover reg forms

theorem projective_coordinate_field {n : ℕ} (y : Fin n → Ω)
    (h : ProjectiveSections k (IntermediateField.adjoin k (Set.range y)))
    (f : K →ₐ[k] Ω) (W : IntermediateField k K)
    (eq : W.map f = IntermediateField.adjoin k (Set.range y)) :
    GeneralType k W := by
  classical
  let e := (W.equivMap f).trans (IntermediateField.equivOfEq eq)
  apply general_type_equiv e.symm
  apply h.general
  rw [IntermediateField.fg_top_iff]
  have fg : (IntermediateField.adjoin k (Set.range y)).FG := by
    refine ⟨Finset.univ.image y,?_⟩
    simp
  exact IntermediateField.essFiniteType_iff.mpr fg

end Q473Plus.Effect.Atlas


