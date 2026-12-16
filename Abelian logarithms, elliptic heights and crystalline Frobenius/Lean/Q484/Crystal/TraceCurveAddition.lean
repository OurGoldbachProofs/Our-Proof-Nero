import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1000000
variable {S X Y Z : Scheme.{u}}

/-- Only the restriction to pairs over the same base point is used. -/
noncomputable def traceCurveAddition (a : X ⟶ S) (μ : pullback a a ⟶ X)
    (P Q : Z ⟶ X) : Z ⟶ X := by
  classical
  exact if h : P ≫ a = Q ≫ a then pullback.lift P Q h ≫ μ else P

theorem trace_curve_addition_eq (a : X ⟶ S) (μ : pullback a a ⟶ X)
    (P Q : Z ⟶ X) (h : P ≫ a = Q ≫ a) :
    traceCurveAddition a μ P Q = pullback.lift P Q h ≫ μ := by
  classical
  exact dif_pos h

theorem trace_curve_addition_over (a : X ⟶ S) (μ : pullback a a ⟶ X)
    (hμ : μ ≫ a = pullback.fst a a ≫ a)
    (s : Z ⟶ S) (P Q : Z ⟶ X) (hp : P ≫ a = s) (hq : Q ≫ a = s) :
    traceCurveAddition a μ P Q ≫ a = s := by
  rw [trace_curve_addition_eq a μ P Q (hp.trans hq.symm), Category.assoc, hμ,
    ← Category.assoc, pullback.lift_fst, hp]

theorem trace_curve_addition_base_change {W : Scheme.{u}} (a : X ⟶ S)
    (μ : pullback a a ⟶ X) (P Q : Z ⟶ X) (h : P ≫ a = Q ≫ a) (g : W ⟶ Z) :
    g ≫ traceCurveAddition a μ P Q = traceCurveAddition a μ (g ≫ P) (g ≫ Q) := by
  have h' : (g ≫ P) ≫ a = (g ≫ Q) ≫ a := by rw [Category.assoc,Category.assoc,h]
  have e : g ≫ pullback.lift P Q h = pullback.lift (g ≫ P) (g ≫ Q) h' := by
    apply pullback.hom_ext <;> simp
  rw [trace_curve_addition_eq a μ P Q h,trace_curve_addition_eq a μ _ _ h',
    ← Category.assoc,e]

noncomputable def traceCurveSquare (a : X ⟶ S) (b : Y ⟶ S)
    (m : X ⟶ Y) (hm : m ≫ b = a) : pullback a a ⟶ pullback b b :=
  pullback.lift (pullback.fst a a ≫ m) (pullback.snd a a ≫ m)
    (by rw [Category.assoc,Category.assoc,hm,pullback.condition])

theorem trace_curve_addition_natural (a : X ⟶ S) (b : Y ⟶ S)
    (m : X ⟶ Y) (hm : m ≫ b = a)
    (μ : pullback a a ⟶ X) (ν : pullback b b ⟶ Y)
    (square : μ ≫ m = traceCurveSquare a b m hm ≫ ν)
    (P Q : Z ⟶ X) (h : P ≫ a = Q ≫ a) :
    traceCurveAddition a μ P Q ≫ m = traceCurveAddition b ν (P ≫ m) (Q ≫ m) := by
  have h' : (P ≫ m) ≫ b = (Q ≫ m) ≫ b := by
    rw [Category.assoc,Category.assoc,hm,h]
  have e : pullback.lift P Q h ≫ traceCurveSquare a b m hm =
      pullback.lift (P ≫ m) (Q ≫ m) h' := by
    apply pullback.hom_ext <;> simp [traceCurveSquare]
  rw [trace_curve_addition_eq a μ P Q h,trace_curve_addition_eq b ν _ _ h',
    Category.assoc,square,← Category.assoc,e]

theorem trace_curve_addition_hom (b : Y ⟶ S) (m : X ⟶ Y)
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ Y)
    (square : μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν)
    (s : Z ⟶ S) (P Q : Z ⟶ X) (hp : P ≫ m ≫ b = s) (hq : Q ≫ m ≫ b = s) :
    traceCurveAddition (m ≫ b) μ P Q ≫ m = traceCurveAddition b ν (P ≫ m) (Q ≫ m) :=
  trace_curve_addition_natural (m ≫ b) b m rfl μ ν square P Q (hp.trans hq.symm)

end Q484.Crystal
