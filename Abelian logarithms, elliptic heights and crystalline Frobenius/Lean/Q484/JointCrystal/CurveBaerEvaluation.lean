import Q484.JointCrystal.CurveBaerOfFibre
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height

variable {L : Type} [Field L] {X Y G H T : Over (Spec (.of L))}
    [GrpObj G] [GrpObj H] [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : G ⟶ A.variety) (q : H ⟶ A.variety)
    (u : X ⟶ G) (v : X ⟶ H) (sq : IsPullback u v p q)
    (hp : curveHasSections p) (hq : curveHasSections q)
    (a : T ⟶ G) (b : T ⟶ H)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ w, w ≫ a = z)
    (kb : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ w, w ≫ b = z)
    (inc : T ⨯ T ⟶ X) (hi : inc ≫ u = prod.fst ≫ a) (hj : inc ≫ v = prod.snd ≫ b)

set_option maxHeartbeats 1800000 in
theorem curve_baer_evaluation {D : Type} [AddCommGroup D]
    [IsMonHom u] [IsMonHom v] [IsMonHom p]
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ w, w ≫ j = z)
    (zero : j ≫ r = 1)
    (f : X ⟶ Y) (g : G ⟶ Y) (δ : H ⟶ T) [IsMonHom f] [IsMonHom g] [IsMonHom δ]
    (sum : inc ≫ f = (prod.fst * prod.snd) ≫ j)
    (left : a ≫ g = j) (right : b ≫ δ = 𝟙 T)
    (overF : f ≫ r = u ≫ p) (overG : g ≫ r = p)
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D) 
    (x : Over.mk (fieldSpecMap L L) ⟶ G) (y : Over.mk (fieldSpecMap L L) ⟶ H)
    (eq : x ≫ p = y ≫ q) :
    (curveBaerOfFibre A p q u v sq hp hq a b ka kb inc hi hj j r dst zero
      f g δ sum left right overF overG read).Evaluates
      (read (Additive.ofMul (sq.lift x y eq ≫ f)))
      (read (Additive.ofMul (x ≫ g))) (read (Additive.ofMul (y ≫ δ ≫ j))) := by
  refine ⟨Additive.ofMul (sq.lift x y eq),rfl,?_,?_⟩
  · change read (Additive.ofMul (sq.lift x y eq ≫ u ≫ g)) = _
    rw [← Category.assoc,sq.lift_fst]
  · change read (Additive.ofMul (sq.lift x y eq ≫ (v ≫ δ) ≫ j)) = _
    rw [Category.assoc,← Category.assoc (sq.lift x y eq),sq.lift_snd]

end Q484.JointCrystal
