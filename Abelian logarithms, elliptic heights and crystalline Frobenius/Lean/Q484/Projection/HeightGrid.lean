import Q484.Projection.HeightSum
import Q484.Projection.HeightBlock
import Q484.AddChange.RowHeight
import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.Local Q484.Readout
open Q484.Projection.ProjectiveChart Q484.AddChange
open scoped CategoryTheory.MonObj
namespace Q484.Projection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

theorem grid_height {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) (n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (N : ℕ) [NeZero N]
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) R →
        ∀ (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x),
          ∃ (f : FinitePlace L → ℝ) (a : InfinitePlace L → ℝ),
            (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
            (∀ (v : FinitePlace L) j u, v (sectionValue C.U (C.coord u)
              (gridBlock Q label x j).toMul.left (hx j)) ≤ Real.exp (f v)) ∧
            (∀ (v : InfinitePlace L) j u, ‖v.embedding (sectionValue C.U (C.coord u)
              (gridBlock Q label x j).toMul.left (hx j))‖ ≤ Real.exp (a v)) ∧
            ∀ s, coefficientCost s f a ≤ H * (1 + Real.log N) := by
  classical
  obtain ⟨B,hB,h⟩ := row_height E e he i C.U hU.le C.coord R hsil
  refine ⟨(Fintype.card (Option (Fin n)) : ℝ) * B, by positivity, ?_⟩
  intro L _ _ _ N _ Q label hQ x hx
  have step (j : Option (Fin n)) :=
    let d := heightBlock Q _ label x hQ j
    have hy : (E.project _ (gridBlock Q label x j)).toMul.left (⊥ : PrimeSpectrum L) ∈
        e ⁻¹ᵁ U K i := hU.ge (hx j)
    h L (gridBlock Q label x j) N d.choose (NeZero.pos N) d.choose_spec.1 d.choose_spec.2 hy
  choose hb f a hf ha hf' ha' hc using step
  refine ⟨fun v => ∑ j, f j v, fun v => ∑ j, a j v,
    fun v => Finset.sum_nonneg (fun j _ => hf j v),
    fun v => Finset.sum_nonneg (fun j _ => ha j v), ?_, ?_, ?_⟩
  · intro v j u
    exact (hf' j v u).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun k => f k v) (fun k _ => hf k v) (Finset.mem_univ j)))
  · intro v j u
    exact (ha' j v u).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (f := fun k => a k v) (fun k _ => ha k v) (Finset.mem_univ j)))
  · intro s
    rw [heightSum]
    refine (Finset.sum_le_sum (fun j _ => hc j s)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Q484.Projection
