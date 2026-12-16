import Q484.Curve.StackedSpanRank
import Q484.Curve.StackedAlgebraicPart

namespace Q484.Curve
open Module

theorem stacked_field_formula {F L ι E G : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] [Fintype ι]
    (m n a : ι → ℕ) (B : ι → Type*) [∀ j, Fintype (B j)]
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (dim : ∑ j, Fintype.card (B j) * a j = finrank L E)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (log : G → E)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2))
    (membership : ∀ y, y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k))) :
    finrank L (Submodule.span L (Set.range log)) =
      ∑ j, Fintype.card (B j) * min (a j) (m j*n j) ∧
    (∀ y, (∀ j b p, R j b y p ∈ Set.range (algebraMap F L)) →
      (y ∈ Submodule.span L (Set.range log) ↔ ∀ j, m j*n j < a j → ∀ b, R j b y = 0)) ∧
    ((∑ j, Fintype.card (B j) * min (a j) (m j*n j)) = finrank L E →
      Submodule.span L (Set.range log) = ⊤) := by
  classical
  have hr := stackedSpanRank_of_dim m n a B R sep dim stack log generic membership
  have flip (j : ι) := min_comm (m j*n j) (a j)
  simp_rw [flip] at hr
  refine ⟨hr,?_,?_⟩
  · intro y alg
    refine stackedAlgebraicPart m n a B R stack ?_ generic y (membership y) alg
    intro j
    apply Fintype.equivOfCardEq
    simp [Nat.add_sub_of_le (min_le_right (m j * n j) (a j))]
  · intro eq
    let q : E →ₗ[L] (∀ j, B j → Fin (a j) → L) := LinearMap.pi fun j => LinearMap.pi (R j)
    have hi : Function.Injective q := fun x y h => sep x y fun j b => congrFun (congrFun h j) b
    letI : FiniteDimensional L E := Module.Finite.of_injective q hi
    exact Submodule.eq_top_of_finrank_eq (hr.trans eq)

end Q484.Curve

