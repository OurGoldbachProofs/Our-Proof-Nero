import Q484.AddSection.MaxChart
import Q484.AddBounds.StandardVector
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart
noncomputable section
set_option maxHeartbeats 1600000

variable {K I L : Type} [Field K] [NormedField L] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1)

theorem chartVector_add {C : ℝ} (h : standardErrorBound E e s L C)
    (b c : E.ambientPoints L) (u : MaxChart e (E.project _ b)) (v : MaxChart e (E.project _ c))
    (w : MaxChart e (E.project _ (b+c))) (i : Fin E.degree) :
    ‖chartVector E e s (b+c) w i - (chartVector E e s b u i + chartVector E e s c v i)‖ ≤ C := by
  let a : Fin 3 → I := ![u.idx, v.idx, w.idx]
  let y : Fin 3 → A.pointsOver L := ![E.project _ b, E.project _ c, E.project _ (b+c)]
  let x : Fin 3 → I → L := ![u.coord, v.coord, w.coord]
  have hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r) := by
    intro r
    fin_cases r
    · exact u.mem
    · exact v.mem
    · exact w.mem
  have hx : ∀ r, Normalized ((y r).toMul.left ≫ e) (x r) := by
    intro r
    fin_cases r
    · exact u.normed
    · exact v.normed
    · exact w.normed
  have ha : ∀ r, x r (a r) = 1 := by
    intro r
    fin_cases r
    · exact u.unit
    · exact v.unit
    · exact w.unit
  rw [← sub_sub]
  exact h a y hy x hx ha (map_add (E.project _) b c).symm b c rfl rfl i

def defaultVector (b : E.ambientPoints L) : Fin E.degree → L :=
  chartVector E e s b (chosenChart e (E.project _ b))

include hs0 in
theorem defaultVector_zero (i : Fin E.degree) :
    defaultVector E e s (0 : E.ambientPoints L) i = 0 :=
  congrFun (chartVector_zero E e s hs0 (chosenChart e _)) i

theorem defaultVector_step {C : ℝ} (h : standardErrorBound E e s L C)
    (c : E.ambientPoints L) (v : MaxChart e (E.project _ c)) (i : Fin E.degree)
    (b : E.ambientPoints L) :
    ‖defaultVector E e s (b+c) i - (defaultVector E e s b i + chartVector E e s c v i)‖ ≤ C :=
  chartVector_add E e s h b c (chosenChart e _) v (chosenChart e _) i

theorem defaultVector_defect {C : ℝ} (h : standardErrorBound E e s L C)
    (i : Fin E.degree) (b c : E.ambientPoints L) :
    ‖defaultVector E e s (b+c) i - (defaultVector E e s b i + defaultVector E e s c i)‖ ≤ C :=
  defaultVector_step E e s h c (chosenChart e _) i b
end
end Q484.AddSection
