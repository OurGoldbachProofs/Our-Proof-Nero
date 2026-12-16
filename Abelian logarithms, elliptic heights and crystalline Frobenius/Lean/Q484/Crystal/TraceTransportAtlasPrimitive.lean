import Q484.Crystal.TraceTransportVertical
import Q484.Crystal.KahlerSmall

namespace Q484.Crystal.TracePathAtlas
open TrivSqZeroExt KaehlerDifferential
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}
  (P : TracePathAtlas R A B I N J) (h : DividedPowers I)
  (pos : 0 < N) (hN : (N : A) = 0)

variable [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]
  (Q : TracePathAtlas R (TrivSqZeroExt A Ω[A⁄R]) B (splitIdeal I Ω[A⁄R]) N (Bool × J))
  (hN' : (N : TrivSqZeroExt A Ω[A⁄R]) = 0)
  (left : ∀ i x, Q.f (false,i) x = algebraMap A (TrivSqZeroExt A Ω[A⁄R]) (P.f i x))
  (right : ∀ i x, Q.f (true,i) x = splitGraph (D R A) (P.f i x))
  (tiny : ∀ i, (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).fst = 0)

  (bottom : ∀ i j w, Q.integral (splitPD h Ω[A⁄R]) pos hN' (false,i) (false,j) w =
      algebraMap A (TrivSqZeroExt A Ω[A⁄R]) (P.integral h pos hN i j w))
  (top : ∀ i j w, Q.integral (splitPD h Ω[A⁄R]) pos hN' (true,i) (true,j) w =
      splitGraph (D R A) (P.integral h pos hN i j w))

include left right tiny bottom top in
theorem differential_pair (i j : J) (x y : B) :
    D R A (P.integral h pos hN i j (x • D R B y)) =
      P.f j x • D R A (P.f j y) - P.f i x • D R A (P.f i y) := by
  have sq := (Q.integral_triangle (splitPD h Ω[A⁄R]) pos hN' (false,i) (true,i) (true,j)).symm.trans
    (Q.integral_triangle (splitPD h Ω[A⁄R]) pos hN' (false,i) (false,j) (true,j))
  have e := DFunLike.congr_fun sq (x • D R B y)
  rw [LinearMap.add_apply,LinearMap.add_apply,top,bottom] at e
  have a := congrArg TrivSqZeroExt.snd e
  rw [snd_add,snd_add,P.vertical h pos Q hN' left right tiny i,
    P.vertical h pos Q hN' left right tiny j] at a
  change P.f i x • D R A (P.f i y) + D R A (P.integral h pos hN i j (x • D R B y)) =
    (0 : Ω[A⁄R]) + P.f j x • D R A (P.f j y) at a
  rw [zero_add] at a
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans a)

include left right tiny bottom top in
theorem primitive :
    ∃ E : PrimitiveSystem R B A J, E.f = P.f ∧ E.integral = P.integral h pos hN ∧
      ∀ i x y, E.pull i (x • D R B y) = P.f i x • D R A (P.f i y) := by
  choose pull pd sm using fun i => smallPull (P.f i)
  have pair (i : J) (x y : B) : pull i (x • D R B y) = P.f i x • D R A (P.f i y) := by
    rw [sm,pd]
  refine ⟨{
    f := P.f
    pull := pull
    integral := P.integral h pos hN
    pull_D := pd
    dI := ?_
    Id := P.integral_exact h pos hN
    triangle := fun i j k w => DFunLike.congr_fun (P.integral_triangle h pos hN i j k) w
  },rfl,rfl,pair⟩
  intro i j w
  refine kahler_add_ext ((D R A).toLinearMap.comp (P.integral h pos hN i j))
    (pull j - pull i) ?_ w
  intro x y
  rw [LinearMap.comp_apply,LinearMap.sub_apply,pair,pair]
  exact P.differential_pair h pos hN Q hN' left right tiny bottom top i j x y

end Q484.Crystal.TracePathAtlas
