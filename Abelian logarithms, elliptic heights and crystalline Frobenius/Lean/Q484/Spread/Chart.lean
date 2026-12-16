import Q484.Geometry.UniversalStatement
import Q484.Geometry.SectionExtension
import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj

namespace Q484.Spread
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Algebra F K]
  [NontriviallyNormedField L] [Algebra K L] [Algebra F L]
  [scalars : IsScalarTower F K L] {ρ : Type} [Fintype ρ]

section
variable {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  (C : RegularChart X e ρ) (π : Y.left ⟶ X.left)

theorem support_pull (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (h : y.left ≫ π = fieldSpecMap F K ≫ x.left) :
    π (pointSupport Y y) = pointSupport X x := by
  change (y.left ≫ π) (⊥ : PrimeSpectrum K) = x.left (⊥ : PrimeSpectrum F)
  rw [h]
  exact congrArg (fun z : PrimeSpectrum F => x.left z)
    (Subsingleton.elim (α := PrimeSpectrum F) ((fieldSpecMap F K) (⊥ : PrimeSpectrum K)) ⊥)

def pullChart (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left) : RegularChart Y d ρ where
  U := π ⁻¹ᵁ C.U
  he := by
    change π (pointSupport Y d) ∈ C.U
    rw [support_pull π e d h₀]
    exact C.he
  coord i := π.app C.U (C.coord i)

variable (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

theorem evalK_pull (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (h : y.left ≫ π = fieldSpecMap F K ≫ x.left)
    (hx : pointSupport X x ∈ C.U) (hy : pointSupport Y y ∈ (pullChart C π h₀).U)
    (i : ρ) :
    (pullChart C π h₀).evalK y hy i = algebraMap F K (C.evalK x hx i) := by
  refine (sectionValue_pull π C.U (C.coord i) y.left hy).trans ?_
  have aux (z : Spec (.of K) ⟶ X.left) (hz : z = fieldSpecMap F K ≫ x.left)
      (hm : z (⊥ : PrimeSpectrum K) ∈ C.U) :
      sectionValue C.U (C.coord i) z hm = algebraMap F K (C.evalK x hx i) := by
    subst z
    exact sectionValue_fieldSpecMap (K := F) (L := K) C.U (C.coord i) x.left hm hx
  exact aux _ h hy

def chartValues (L : Type) [NontriviallyNormedField L] [Algebra F L]
    (x : fieldSource F ⟶ X) : ρ → L :=
  if h : pointSupport X x ∈ C.U then
    fun i => algebraMap F L (C.evalK x h i)
  else 0

theorem chartValues_pull (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (h : y.left ≫ π = fieldSpecMap F K ≫ x.left) :
    chartValues (pullChart C π h₀) L y = chartValues C L x := by
  have hm : pointSupport Y y ∈ (pullChart C π h₀).U ↔ pointSupport X x ∈ C.U := by
    change π (pointSupport Y y) ∈ C.U ↔ _
    rw [support_pull π x y h]
  unfold chartValues
  by_cases hx : pointSupport X x ∈ C.U
  · rw [dite_eq_left (hm.mpr hx), dite_eq_left hx]
    funext i
    rw [evalK_pull C π h₀ x y h hx (hm.mpr hx) i, ← IsScalarTower.algebraMap_apply F K L]
  · rw [dite_eq_right (mt hm.mp hx), dite_eq_right hx]
end

theorem parameterLimit_pull {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (j : P →+ Q) (s : P → ρ → L) (t : Q → ρ → L) (h : ∀ x, t (j x) = s x)
    {p : ℕ} {x : P} {v : ρ → L} (ht : ParameterLimit (K := L) p t (j x) v) :
    ParameterLimit (K := L) p s x v := by
  obtain ⟨n, hn, hh⟩ := ht
  refine ⟨n, hn, fun m hm => ?_⟩
  simpa only [← map_nsmul, h] using hh m hm

variable {A : AbelianVariety F} {B : AbelianVariety K}

section
variable (C : A.parameters ρ) (π : B.variety.left ⟶ A.variety.left)
  (h₀ : B.origin.left ≫ π = fieldSpecMap F K ≫ A.origin.left)
  (j : A.points →+ B.points)
  (hj : ∀ x, (j x).toMul.left ≫ π = fieldSpecMap F K ≫ x.toMul.left)

include hj in
theorem parameterValues_pull (x : A.points) :
    B.parameterValues (L := L) (pullChart C π h₀) (j x) = A.parameterValues C x :=
  chartValues_pull C π h₀ x.toMul (j x).toMul (hj x)

include hj in
theorem normalizedLog_pull {p : ℕ} {log : B.points →+ (ρ → L)}
    (hl : B.normalizedLog p (pullChart C π h₀) log) :
    A.normalizedLog p C (log.comp j) :=
  fun x => parameterLimit_pull j (A.parameterValues C)
    (B.parameterValues (pullChart C π h₀)) (parameterValues_pull C π h₀ j hj)
    (x := x) (hl (j x))
end

section
variable {E : VectorExtension A} {D : VectorExtension B}
  (C : E.parameters ρ) (π : D.total.left ⟶ E.total.left)
  (h₀ : D.origin.left ≫ π = fieldSpecMap F K ≫ E.origin.left)
  (j : E.points →+ D.points)
  (hj : ∀ x, (j x).toMul.left ≫ π = fieldSpecMap F K ≫ x.toMul.left)

include hj in
theorem vectorParameterValues_pull (x : E.points) :
    D.parameterValues (L := L) (pullChart C π h₀) (j x) = E.parameterValues C x :=
  chartValues_pull C π h₀ x.toMul (j x).toMul (hj x)

include hj in
theorem vectorNormalizedLog_pull {p : ℕ} {log : D.points →+ (ρ → L)}
    (hl : D.normalizedLog p (pullChart C π h₀) log) :
    E.normalizedLog p C (log.comp j) :=
  fun x => parameterLimit_pull j (E.parameterValues C)
    (D.parameterValues (pullChart C π h₀)) (vectorParameterValues_pull C π h₀ j hj)
    (x := x) (hl (j x))
end
end
end Q484.Spread

