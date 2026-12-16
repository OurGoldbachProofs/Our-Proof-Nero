import Q484.Main.ProjectiveCoordinates
import Q484.Geometry.Abelian
import Q484.Geometry.NumberLocal
import Q484.Geometry.LocalNorm
import Q484.Local.Distance

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
  [NormedAlgebra ℚ_[p] L]

def valuationSubring (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [NormedAlgebra ℚ_[p] L] : Subring L where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := le_of_eq (norm_one)
  zero_mem' := by simp
  add_mem' {x y} hx hy := ((local_norm p L).2.1 x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg y) hx).trans hy
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, norm_neg] using hx

def reductionDistance (x : L) (hx : ‖x‖ ≤ 1) : ℝ :=
  Q484.Local.hyperplaneDistance (valuationSubring p L) (fun a => a.property)
    (local_norm p L).2.1 ⟨x,hx⟩

theorem reductionDistance_eq (x : L) (hx : ‖x‖ ≤ 1) :
    reductionDistance p L x hx = ‖x‖ :=
  Q484.Local.hyperplaneDistance_eq (valuationSubring p L) (fun a => a.property)
    (local_norm p L).2.1 ⟨x,hx⟩

/-- Corpet, Theorem 0.2 with the model distance of p. 4, Proposition 1.1(ii).
The variety and its embedding descend to a finite extension of Qp inside L.
The closed subscheme is the pullback of the coordinate hyperplane. -/
def corpetModel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ i : I, ∃ c : ℝ, 0 < c ∧
        ∀ (P : A.pointsOver L), (∃ n : ℕ, 0 < n ∧ n • P = 0) →
        ∀ (x : I → L) (hx : Normalized (P.toMul.left ≫ f) x),
          x i = 0 ∨ c < reductionDistance p L (x i) (hx.bound i)

variable [CharZero L] [CompleteSpace L] [IsAlgClosed L]
  {K I : Type} [Field K] [Algebra K L] [Fintype I] (A : AbelianVariety K)
  (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]

theorem torsion_separation (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (hf : f ≫ projection I K = A.variety.hom)
    (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : A.pointsOver L) (n : ℕ), 0 < n → n • P = 0 →
      inChart (P.toMul.left ≫ f) i → ∀ x, Normalized (P.toMul.left ≫ f) x → c ≤ ‖x i‖ := by
  obtain ⟨c,hc,h⟩ := cor p L dense K M A I f hf i
  refine ⟨c,hc,?_⟩
  intro P n hn hP hi x hx
  have ht := (h P ⟨n,hn,hP⟩ x hx).resolve_left ((hx.mem i).mpr hi)
  rw [reductionDistance_eq] at ht
  exact ht.le

theorem global_separation [NumberField K] (cor : corpetModel)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (hf : f ≫ projection I K = A.variety.hom)
    (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : A.pointsOver L) (n : ℕ), 0 < n → n • P = 0 →
      inChart (P.toMul.left ≫ f) i → ∀ x, Normalized (P.toMul.left ≫ f) x → c ≤ ‖x i‖ :=
  torsion_separation p L A f cor dense (numberLocal p K L) hf i

end
end Q484.Main

