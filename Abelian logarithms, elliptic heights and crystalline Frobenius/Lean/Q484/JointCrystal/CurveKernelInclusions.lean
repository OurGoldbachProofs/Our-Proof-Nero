import Q484.JointCrystal.CurveFibreSections
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal

variable {K : Type} [Field K] {X Y G H T A : Over (Spec (.of K))}
    [GrpObj A]

theorem curve_pull_inclusion (p : G ⟶ A) (n : A ⟶ A) [IsMonHom n]
    (u : X ⟶ G) (v : X ⟶ A) (sq : IsPullback u v p n)
    (a : T ⟶ G) (zero : a ≫ p = 1) :
    ∃ i : T ⟶ X, i ≫ u = a ∧ i ≫ v = 1 := by
  have w : a ≫ p = (1 : T ⟶ A) ≫ n := by rw [zero,MonObj.one_comp]
  exact ⟨sq.lift a 1 w,sq.lift_fst _ _ _,sq.lift_snd _ _ _⟩

theorem curve_fibre_inclusion (p : G ⟶ A) (q : H ⟶ A)
    (u : X ⟶ G) (v : X ⟶ H) (sq : IsPullback u v p q)
    (a : T ⟶ G) (b : T ⟶ H) (za : a ≫ p = 1) (zb : b ≫ q = 1) :
    ∃ i : T ⨯ T ⟶ X, i ≫ u = prod.fst ≫ a ∧ i ≫ v = prod.snd ≫ b := by
  have w : ((prod.fst : T ⨯ T ⟶ T) ≫ a) ≫ p = (prod.snd ≫ b) ≫ q := by
    rw [Category.assoc,Category.assoc,za,zb,MonObj.comp_one,MonObj.comp_one]
  exact ⟨sq.lift _ _ w,sq.lift_fst _ _ _,sq.lift_snd _ _ _⟩

end Q484.JointCrystal
