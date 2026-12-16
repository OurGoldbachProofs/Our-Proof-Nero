import Q484.Signed.CMMarkShearMVDegree
import Q484.Signed.CMMarkShearFin
import Q484.Signed.CMMarkShearMap

namespace Q484.Signed
open Q484.Crystal MvPolynomial
open scoped Classical
variable {F I J V W : Type} [CommRing F] {m : ℕ}

private def shearBound (P : Polynomial (MvPolynomial W (MvPolynomial V F))) (a : ℕ) : Prop :=
  ∀ k d, ((P.coeff k).coeff d).totalDegree ≤ a

variable {P Q : Polynomial (MvPolynomial W (MvPolynomial V F))} {a b : ℕ}

private theorem shearAdd (hp : shearBound P a) (hq : shearBound Q b) :
    shearBound (P+Q) (max a b) := by
  intro k d
  rw [Polynomial.coeff_add, MvPolynomial.coeff_add]
  exact (totalDegree_add _ _).trans (max_le_max (hp k d) (hq k d))

private theorem shearSub (hp : shearBound P a) (hq : shearBound Q b) :
    shearBound (P-Q) (max a b) := by
  intro k d
  rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le_max (hp k d) (hq k d))

private theorem shearMul (hp : shearBound P a) (hq : shearBound Q b) :
    shearBound (P*Q) (a+b) :=
  cm_mark_shear_mv_degree_mul P Q hp hq

private theorem shearC {z : MvPolynomial V F} (hz : z.totalDegree ≤ a) :
    shearBound (W := W) (Polynomial.C (MvPolynomial.C z)) a := by
  intro k d
  rw [Polynomial.coeff_C]
  split
  · rw [MvPolynomial.coeff_C]
    split
    · exact hz
    · simp
  · simp

private theorem shearVar (w : W) :
    shearBound (V := V) (F := F) (Polynomial.C (MvPolynomial.X w)) 0 := by
  intro k d
  rw [Polynomial.coeff_C]
  split
  · rw [MvPolynomial.coeff_X]
    split <;> simp
  · simp

private theorem shearX : shearBound (V := V) (F := F) (W := W) Polynomial.X 0 := by
  intro k d
  rw [Polynomial.coeff_X]
  split
  · rw [MvPolynomial.coeff_one]
    split <;> simp
  · simp

private theorem shearOne : shearBound (V := V) (F := F) (W := W) 1 0 := by
  simpa using (shearC (W := W) (z := (1 : MvPolynomial V F)) (a := 0) (by simp))

variable (i : J → I) (n : F) (l : I → Fin 2 → MvPolynomial V F)
    (g χ q : J → MvPolynomial V F)
    (hl : ∀ j a, (l j a).totalDegree ≤ 1) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (hχ : ∀ j, (χ j).totalDegree ≤ 1) (hq : ∀ j, (q j).totalDegree ≤ 1)

include hl hg hχ hq in
theorem cm_shear_polynomial_totalDegree (u : Col I J) (k : ℕ) (d : Col I J →₀ ℕ) :
    (((cmShearPolynomial i (MvPolynomial.C n) l g χ q u).coeff k).coeff d).totalDegree ≤ 2 := by
  have v := shearVar (W := Col I J) (V := V) (F := F)
  have x := shearX (W := Col I J) (V := V) (F := F)
  have o := shearOne (W := Col I J) (V := V) (F := F)
  have hn := shearC (W := Col I J) (z := (MvPolynomial.C n : MvPolynomial V F))
    (a := 0) (by simp)
  cases u with
  | scalar => exact (v .scalar k d).trans (by decide)
  | moving a b => exact (v (.moving a b) k d).trans (by decide)
  | fixed a b => exact (v (.fixed a b) k d).trans (by decide)
  | log j a =>
    have h := shearAdd (v (.log j a))
      (shearMul (shearMul (shearMul (shearSub x o) hn) (shearC (hl j a))) (v .scalar))
    exact (h k d).trans (by decide)
  | center j =>
    have h := shearSub (shearAdd (shearC (W := Col I J) (hg j))
      (shearMul (shearC (hχ j)) (shearC (hl (i j) 0))))
      (shearMul (shearMul x (shearC (hq j))) (shearC (hl (i j) 1)))
    exact shearAdd (shearAdd (v (.center j))
      (shearMul (shearMul (shearSub o x) (shearC (hq j))) (v (.log (i j) 1))))
      (shearMul (shearMul (shearMul (shearSub x o) hn) h) (v .scalar)) k d

include hl hg hχ hq in
theorem cm_shear_fin_totalDegree (e : Col I J ≃ Fin m) (u : Fin m) (k : ℕ) (d : Fin m →₀ ℕ) :
    (((cmShearFin e i (MvPolynomial.C n) l g χ q u).coeff k).coeff d).totalDegree ≤ 2 := by
  rw [cmShearFin, Polynomial.coeff_map]
  let p := (cmShearPolynomial i (MvPolynomial.C n) l g χ q (e.symm u)).coeff k
  change ((MvPolynomial.rename e p).coeff d).totalDegree ≤ 2
  by_cases hz : (MvPolynomial.rename e p).coeff d = 0
  · simp [hz]
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e p d hz
  rw [coeff_rename_mapDomain e e.injective]
  exact cm_shear_polynomial_totalDegree i n l g χ q hl hg hχ hq _ _ _

include hl hg hχ hq in
theorem cm_shear_fin_coeff_totalDegree (e : Col I J ≃ Fin m) (t u : Fin m → ℕ) (k : ℕ) :
    (cmShearCoeff (cmShearFin e i (MvPolynomial.C n) l g χ q) t u k).totalDegree ≤
      2 * ∑ j, t j :=
  cm_mark_shear_mv_degree _ t (cm_shear_fin_totalDegree i n l g χ q hl hg hχ hq e)
    k (Finsupp.equivFunOnFinite.symm u)

end Q484.Signed
