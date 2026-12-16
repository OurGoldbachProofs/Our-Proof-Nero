import Q484.Crystal.TraceTransportRealized
import Q484.Crystal.KahlerPrimitiveCompose

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R]
variable {B C T U V S X Y Z : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J H₁ N₁ K L₂ M₂ J₂ : Type*} (P : PrimitiveCover R B C T U V S L M J)
  (Q : PrimitiveCover R U V S X Y Z H₁ N₁ K)


  (H : PrimitiveCover R B C T X Y Z L₂ M₂ J₂)
  {D₀ : Ideal R} {g : DividedPowers D₀} {N : ℕ}

set_option maxHeartbeats 1200000 in
theorem trace_transport_one_compose (i : L) (j : M) (k : H₁) (m : N₁) (r : L₂) (s : M₂)
    (hP : P.realized g N) (hQ : Q.realized g N) (hH : H.realized g N)
    (left : ∀ x, H.left.f r x = Q.left.f k (P.left.f i x))
    (right : ∀ y, H.right.f s y = Q.right.f m (P.right.f j y))
    (integral : ∀ w, H.both.integral (H.l r) (H.r s) w =
      (P.both.compose Q.both).integral (P.l i,Q.l k) (P.r j,Q.r m) w)
    (both : ∀ x, H.both.f (H.l r) x = Q.both.f (Q.l k) (P.both.f (P.l i) x)) :
    H.homologyMap r s = (Q.homologyMap k m).comp (P.homologyMap i j) := by
  have hl (w : Ω[B⁄R]) : H.left.pull r w = Q.left.pull k (P.left.pull i w) := by
    refine kahler_add_ext (H.left.pull r) ((Q.left.pull k).comp (P.left.pull i)) ?_ w
    intro x y
    rw [LinearMap.comp_apply,hH.1,hP.1,hQ.1,left,left]
  have hr (w : Ω[C⁄R]) : H.right.pull s w = Q.right.pull m (P.right.pull j w) := by
    refine kahler_add_ext (H.right.pull s) ((Q.right.pull m).comp (P.right.pull j)) ?_ w
    intro x y
    rw [LinearMap.comp_apply,hH.2.1,hP.2.1,hQ.2.1,right,right]
  have one (z : ((Ω[B⁄R] × Ω[C⁄R]) × T)) :
      H.oneMap r s z = (P.compose Q).oneMap (i,k) (j,m) z := by
    apply Prod.ext
    · exact Prod.ext (hl _) (hr _)
    · exact congrArg₂ (fun a b : Z => a-b) (both z.2)
        (integral (KaehlerDifferential.map R R C T z.1.2))
  have hc : H.classes r s = (P.compose Q).classes (i,k) (j,m) := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      have e : H.cycles r s z = (P.compose Q).cycles (i,k) (j,m) z :=
        Subtype.ext (one z.val)
      exact congrArg (Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R X Y Z) _
        (kahlerTotalSquare R X Y Z))) e
  rw [← P.compose_homology Q i j k m]
  unfold PrimitiveCover.homologyMap
  rw [hc]

end Q484.Crystal
