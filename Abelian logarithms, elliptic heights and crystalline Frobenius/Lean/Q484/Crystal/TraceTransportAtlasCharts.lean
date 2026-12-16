import Q484.Crystal.TraceTransportAtlasPrimitive
import Q484.Crystal.TraceTransportAtlasBase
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

  [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]]
  {D₀ : Ideal R} (g : DividedPowers D₀)
  (base : I = D₀.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
  (p₀ : ∀ i, (traceTruncBase N (traceGraphAlg (0 : Derivation R A Ω[A⁄R]))).comp
    (P.path i) = Q.path (false,i))
  (p₁ : ∀ i, (traceTruncBase N (traceGraphAlg (D R A))).comp
    (P.path i) = Q.path (true,i))
  (c₀ : ∀ i j, traceGraphAlg (0 : Derivation R A Ω[A⁄R]) (P.ev i j (AdjoinRoot.root _)) =
    Q.ev (false,i) (false,j) (AdjoinRoot.root _))
  (c₁ : ∀ i j, traceGraphAlg (D R A) (P.ev i j (AdjoinRoot.root _)) =
    Q.ev (true,i) (true,j) (AdjoinRoot.root _))

include hN' left right tiny base pd p₀ p₁ c₀ c₁ in
theorem primitive_of_charts :
    ∃ E : PrimitiveSystem R B A J, E.f = P.f ∧ E.integral = P.integral h pos hN ∧
      ∀ i x y, E.pull i (x • D R B y) = P.f i x • D R A (P.f i y) := by
  apply P.primitive h pos hN Q hN' left right tiny
  · intro i j w
    exact P.base_integral Q h (splitPD h Ω[A⁄R]) pos hN hN'
      (traceGraphAlg (0 : Derivation R A Ω[A⁄R])) (trace_graph_alg_dp g h base pd _)
      (fun i => (false,i)) p₀ c₀ i j w
  · intro i j w
    exact P.base_integral Q h (splitPD h Ω[A⁄R]) pos hN hN'
      (traceGraphAlg (D R A)) (trace_graph_alg_dp g h base pd _)
      (fun i => (true,i)) p₁ c₁ i j w

end Q484.Crystal.TracePathAtlas
