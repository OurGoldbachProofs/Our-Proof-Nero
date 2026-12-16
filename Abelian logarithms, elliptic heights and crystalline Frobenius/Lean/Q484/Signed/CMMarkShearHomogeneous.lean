import Q484.Signed.CMMarkShearCoordinates

namespace Q484.Signed
open Q484.Crystal MvPolynomial
open scoped Classical

variable {A ι I T : Type} [CommRing A] {d : ℕ}

private def shearHom (P : Polynomial (MvPolynomial ι A)) (a : ℕ) : Prop :=
  ∀ k, (P.coeff k).IsHomogeneous a

variable {P Q : Polynomial (MvPolynomial ι A)} {a b : ℕ}

private theorem shearHom.add (hp : shearHom P a) (hq : shearHom Q a) :
    shearHom (P+Q) a := by
  intro k
  rw [Polynomial.coeff_add]
  exact (hp k).add (hq k)

private theorem shearHom.sub (hp : shearHom P a) (hq : shearHom Q a) :
    shearHom (P-Q) a := by
  intro k
  rw [Polynomial.coeff_sub,sub_eq_add_neg]
  exact (hp k).add (hq k).neg

private theorem shearHom.mul (hp : shearHom P a) (hq : shearHom Q b) :
    shearHom (P*Q) (a+b) := by
  intro k
  rw [Polynomial.coeff_mul]
  apply IsHomogeneous.sum
  exact fun ij _ => (hp ij.1).mul (hq ij.2)

private theorem shearHom.const {q : MvPolynomial ι A} (h : q.IsHomogeneous a) :
    shearHom (Polynomial.C q) a := by
  intro k
  rw [Polynomial.coeff_C]
  split
  · exact h
  · intro i hi
    simp at hi

private theorem shearHom.one : shearHom (ι := ι) (A := A) 1 0 := by
  simpa using shearHom.const (isHomogeneous_C ι (1 : A))

private theorem shearHom.param : shearHom (ι := ι) (A := A) Polynomial.X 0 := by
  intro k
  rw [Polynomial.coeff_X]
  split
  · simpa using isHomogeneous_C ι (1 : A)
  · intro i hi
    simp at hi

theorem cm_shear_polynomial_homogeneous (i : T → I) (n : A) (l : I → Fin 2 → A)
    (g χ q : T → A) (u : Col I T) (k : ℕ) :
    ((cmShearPolynomial i n l g χ q u).coeff k).IsHomogeneous 1 := by
  have v := fun j : Col I T => shearHom.const (isHomogeneous_X A j)
  have c := fun z : A => shearHom.const (isHomogeneous_C (Col I T) z)
  have x := shearHom.param (ι := Col I T) (A := A)
  have o := shearHom.one (ι := Col I T) (A := A)
  cases u with
  | scalar => exact v .scalar k
  | moving a b => exact v (.moving a b) k
  | fixed a b => exact v (.fixed a b) k
  | log j a =>
    exact ((v (.log j a)).add ((((x.sub o).mul (c n)).mul (c (l j a))).mul (v .scalar))) k
  | center j =>
    have h := ((c (g j)).add ((c (χ j)).mul (c (l (i j) 0)))).sub
      ((x.mul (c (q j))).mul (c (l (i j) 1)))
    exact (((v (.center j)).add (((o.sub x).mul (c (q j))).mul (v (.log (i j) 1)))).add
      ((((x.sub o).mul (c n)).mul h).mul (v .scalar))) k

theorem cm_shear_fin_homogeneous (e : Col I T ≃ Fin d) (i : T → I) (n : A)
    (l : I → Fin 2 → A) (g χ q : T → A) (u : Fin d) (k : ℕ) :
    ((cmShearFin e i n l g χ q u).coeff k).IsHomogeneous 1 := by
  rw [cmShearFin,Polynomial.coeff_map]
  change (rename e ((cmShearPolynomial i n l g χ q (e.symm u)).coeff k)).IsHomogeneous 1
  exact (cm_shear_polynomial_homogeneous i n l g χ q (e.symm u) k).rename_isHomogeneous

theorem cm_shear_coordinates_homogeneous (F : Type) [CommRing F]
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (a : Fin d) (k : ℕ) :
    ((cmShearCoordinates F e i j n a).coeff k).IsHomogeneous 1 := by
  unfold cmShearCoordinates
  exact cm_shear_fin_homogeneous _ _ _ _ _ _ _ _ _

private theorem shearHom.power (hp : shearHom P 1) (m : ℕ) : shearHom (P^m) m := by
  induction m with
  | zero => rw [pow_zero]; exact shearHom.one
  | succ m ih => rw [pow_succ]; exact ih.mul hp

private theorem shearHom.product (Q : ι → Polynomial (MvPolynomial ι A))
    (t : ι → ℕ) (hQ : ∀ i, shearHom (Q i) 1) (s : Finset ι) :
    shearHom (∏ i ∈ s, (Q i)^(t i)) (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact shearHom.one
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    exact ((hQ x).power (t x)).mul ih

theorem cm_shear_coeff_homogeneous [Fintype ι] (Q : ι → Polynomial (MvPolynomial ι A))
    (t u : ι → ℕ) (k : ℕ) (hQ : ∀ i j, ((Q i).coeff j).IsHomogeneous 1)
    (hne : (∑ i, t i) ≠ ∑ i, u i) : cmShearCoeff Q t u k = 0 := by
  by_contra hn
  unfold cmShearCoeff at hn
  have h := shearHom.product Q t hQ Finset.univ k
  have he : (Finsupp.equivFunOnFinite.symm u).degree = ∑ i, t i := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    apply h
    simpa [mem_support_iff] using hn
  apply hne
  rw [← he,Finsupp.degree_apply]
  change (Finsupp.equivFunOnFinite.symm u).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp)] <;> rfl

theorem cm_shear_coordinates_zero (F : Type) [CommRing F]
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (t u : Fin d → ℕ) (k : ℕ)
    (hne : (∑ a, t a) ≠ ∑ a, u a) :
    cmShearCoeff (cmShearCoordinates F e i j n) t u k = 0 :=
  cm_shear_coeff_homogeneous _ t u k (cm_shear_coordinates_homogeneous F e i j n) hne

end Q484.Signed
