import Q473Plus.Surface.Bracket

namespace Q473Plus.Surface
open Q473Plus.Exact
variable {R : Type*} [CommRing R]

theorem linMat_add (D a b x y z X Y Z : R) :
    linMat D a b x y z + linMat D a b X Y Z =
    linMat D a b (x+X) (y+Y) (z+Z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linMat] <;> ring

theorem semiMat_add (D x y z s X Y Z S : R) :
    semiMat D x y z s + semiMat D X Y Z S =
    semiMat D (x+X) (y+Y) (z+Z) (s+S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semiMat] <;> ring

theorem lin_main_mem (D t c a b x y z : R) :
    linMat D a b x y z ∈ surfaceF D t c a b := by
  simpa using lin_mem D t c a b 1 0 0 x y z

theorem lin_product_mem (D t c a b e f x y z : R) (h₂ : IsUnit (2 : R))
    (hr : ∀ X Y Z, linMat D e f X Y Z ∈ surfaceF D t c a b) :
    linMat D (a*e+D*b*f) (a*f+b*e) x y z ∈
      bracketSpan (matBracket R) (surfaceF D t c a b) := by
  obtain ⟨Y,hY⟩ := (show (2 : R) ∣ y from h₂.dvd)
  obtain ⟨Z,hZ⟩ := (show (2 : R) ∣ z from h₂.dvd)
  have h (r s q X U V : R) :
      matBracket R (linMat D a b r s q) (linMat D e f X U V) ∈
        bracketSpan (matBracket R) (surfaceF D t c a b) :=
    Submodule.subset_span ⟨_, lin_main_mem D t c a b r s q, _, hr X U V, rfl⟩
  have hh := Submodule.add_mem _ (h 0 1 0 0 0 x) (h 1 0 0 0 Y (-Z))
  rw [lin_lin, lin_lin, linMat_add] at hh
  simpa [hY,hZ] using hh

theorem lin_generated (D t c a b k u v x y z : R) (h₂ : IsUnit (2 : R))
    (hn : a^2-D*b^2 = 1) :
    linMat D ((a^2+D*b^2)*k+t^2*u) (2*a*b*k+t^2*v) x y z ∈
      bracketSpan (matBracket R) (surfaceF D t c a b) := by
  have h := lin_product_mem D t c a b (a*k+t^2*(a*u-D*b*v)) (b*k+t^2*(a*v-b*u))
    x y z h₂ (fun X Y Z => lin_mem D t c a b k (a*u-D*b*v) (a*v-b*u) X Y Z)
  have hr : a*(a*k+t^2*(a*u-D*b*v))+D*b*(b*k+t^2*(a*v-b*u)) =
      (a^2+D*b^2)*k+t^2*u := by linear_combination t^2*u*hn
  have hi : a*(b*k+t^2*(a*v-b*u))+b*(a*k+t^2*(a*u-D*b*v)) =
      2*a*b*k+t^2*v := by linear_combination t^2*v*hn
  rw [hr,hi] at h
  exact h

theorem semi_generated (D t c a e x y z s : R) (h₂ : IsUnit (2 : R))
    (ha : IsUnit a) (he : IsUnit e) :
    t • semiMat D x y z (c*s) ∈
      bracketSpan (matBracket R) (surfaceF D t c a (c*e)) := by
  obtain ⟨W,hW⟩ := (show a ∣ x from ha.dvd)
  obtain ⟨Y,hY⟩ := (show a*2 ∣ y from (ha.mul h₂).dvd)
  obtain ⟨Z,hZ⟩ := (show a*2 ∣ z from (ha.mul h₂).dvd)
  obtain ⟨X,hX⟩ := (show e*2 ∣ s-e*W from (he.mul h₂).dvd)
  have h (r q w A B C : R) :
      matBracket R (linMat D a (c*e) r q w) (t • semiMat D A B C (c*0)) ∈
        bracketSpan (matBracket R) (surfaceF D t c a (c*e)) :=
    Submodule.subset_span ⟨_, lin_main_mem D t c a (c*e) r q w, _,
      semi_mem D t c a (c*e) A B C 0, rfl⟩
  have hh := Submodule.add_mem _ (h 0 1 0 0 0 W) (h 1 0 0 X Y (-Z))
  rw [lin_semi,lin_semi,← smul_add,semiMat_add] at hh
  have hs : c*e*W+c*e*(2*X) = c*s := by linear_combination -c*hX
  simpa only [mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, neg_neg,
    add_zero, zero_add, hs, hW, hY, hZ] using hh

theorem surface_bracket_eq (D t c a b : R) (h₂ : IsUnit (2 : R))
    (ha : IsUnit a) (hb : ∃ e : R, IsUnit e ∧ b = c*e)
    (ht : c ∣ t^2) (hn : a^2-D*b^2 = 1) :
    bracketSpan (matBracket R) (surfaceF D t c a b) =
      surfaceF D t c (a^2+D*b^2) (2*a*b) := by
  obtain ⟨e,he,rfl⟩ := hb
  refine le_antisymm (surface_bracket_le D t c a (c*e) ⟨e,rfl⟩ ht) ?_
  apply Submodule.span_le.mpr
  rintro _ (⟨k,u,v,x,y,z,rfl⟩ | ⟨x,y,z,s,rfl⟩)
  · exact lin_generated D t c a (c*e) k u v x y z h₂ hn
  · exact semi_generated D t c a e x y z s h₂ ha he

end Q473Plus.Surface

