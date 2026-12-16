import Q484.Crystal.TraceTransportPathAtlas
import Q484.Crystal.TraceTransportTruncSmall
import Q484.Crystal.TraceTransportDPSquare

namespace Q484.Crystal.TracePathAtlas
open TrivSqZeroExt KaehlerDifferential
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}
  (P : TracePathAtlas R A B I N J) (h : DividedPowers I)
  (pos : 0 < N) (hN : (N : A) = 0)

theorem integral_small (i j : J)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n (P.ev i j (AdjoinRoot.root _)) = 0) (x y : B) :
    P.integral h pos hN i j (x • D R B y) = P.f i x * (P.f j y - P.f i y) := by
  have a := trace_path_integral_small_between h pos hN (P.path i) (P.ev i i) (P.ev i j)
    (P.mem i i) (P.mem i j) (by rw [P.zero,sub_zero]; exact high) x y
  simp only [P.zero,P.target] at a
  exact a

variable [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]
  (Q : TracePathAtlas R (TrivSqZeroExt A Ω[A⁄R]) B (splitIdeal I Ω[A⁄R]) N (Bool × J))
  (hN' : (N : TrivSqZeroExt A Ω[A⁄R]) = 0)
  (left : ∀ i x, Q.f (false,i) x = algebraMap A (TrivSqZeroExt A Ω[A⁄R]) (P.f i x))
  (right : ∀ i x, Q.f (true,i) x = splitGraph (D R A) (P.f i x))
  (tiny : ∀ i, (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).fst = 0)

include left right tiny in
theorem vertical (i : J) (x y : B) :
    (Q.integral (splitPD h Ω[A⁄R]) pos hN' (false,i) (true,i) (x • D R B y)).snd =
      P.f i x • D R A (P.f i y) := by
  have e : Q.ev (false,i) (true,i) (AdjoinRoot.root _) =
      inr (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).snd :=
    TrivSqZeroExt.ext (tiny i) rfl
  rw [Q.integral_small _ _ _ _ _ (by rw [e]; exact splitPD_high h _),
    left,right,left]
  change (P.f i x • (D R A (P.f i y) - 0) +
    MulOpposite.op (P.f i y - P.f i y) • (0 : Ω[A⁄R])) = _
  rw [sub_zero,smul_zero,add_zero]

end Q484.Crystal.TracePathAtlas
