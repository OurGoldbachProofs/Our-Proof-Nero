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
set_option maxHeartbeats 1200000 in
theorem trace_transport_overlap_compose (i : L) (j : M) (k : H₁) (m : N₁) (r : L₂) (s : M₂)
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T]
    (left : ∀ x, H.left.f r x = Q.left.f k (P.left.f i x))
    (right : ∀ y, H.right.f s y = Q.right.f m (P.right.f j y)) :
    (∀ x, H.both.f (H.l r) x = Q.both.f (Q.l k) (P.both.f (P.l i) x)) ∧
    (∀ x, H.both.f (H.r s) x = Q.both.f (Q.r m) (P.both.f (P.r j) x)) := by
  have hl : H.both.f (H.l r) = (Q.both.f (Q.l k)).comp (P.both.f (P.l i)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    apply AlgHom.ext
    intro x
    change H.both.f (H.l r) (algebraMap B T x) =
      Q.both.f (Q.l k) (P.both.f (P.l i) (algebraMap B T x))
    rw [H.lf, P.lf, Q.lf, left]
  have hr : H.both.f (H.r s) = (Q.both.f (Q.r m)).comp (P.both.f (P.r j)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers c)
    apply AlgHom.ext
    intro y
    change H.both.f (H.r s) (algebraMap C T y) =
      Q.both.f (Q.r m) (P.both.f (P.r j) (algebraMap C T y))
    rw [H.rf, P.rf, Q.rf, right]
  exact ⟨fun x => DFunLike.congr_fun hl x, fun x => DFunLike.congr_fun hr x⟩

end Q484.Crystal
