import Q484.Crystal.TraceTransportRecenter

namespace Q484.Crystal
open Polynomial KaehlerDifferential
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}

/-- A local parametrization at every lift, with evaluation at the other lifts. -/
structure TracePathAtlas (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (I : Ideal A) (N : ℕ) (J : Type*) where
  f : J → B →ₐ[R] A
  path : J → B →ₐ[R] AdjoinRoot (X^N : A[X])
  ev : J → J → AdjoinRoot (X^N : A[X]) →ₐ[A] A
  mem : ∀ i j, ev i j (AdjoinRoot.root _) ∈ I
  zero : ∀ i, ev i i (AdjoinRoot.root _) = 0
  target : ∀ i j x, ev i j (path i x) = f j x
  shift : J → J → AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X])
  change : ∀ i j, ((shift i j).restrictScalars R).comp (path j) = path i
  coord : ∀ i j k, ev i k (shift i j (AdjoinRoot.root _)) = ev j k (AdjoinRoot.root _)

namespace TracePathAtlas
variable (P : TracePathAtlas R A B I N J)
  (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)

def integral (i j : J) : Ω[B⁄R] →ₗ[R] A :=
  tracePathIntegral h pos hN (P.path i) 0 (P.ev i j (AdjoinRoot.root _))

theorem integral_exact (i j : J) (x : B) :
    P.integral h pos hN i j (D R B x) = P.f j x - P.f i x := by
  have e := trace_path_integral_exact h pos hN (P.path i) (P.ev i i) (P.ev i j)
    (P.mem i i) (P.mem i j) x
  rw [P.zero,P.target,P.target] at e
  exact e

theorem integral_triangle (i j k : J) :
    P.integral h pos hN i k = P.integral h pos hN i j + P.integral h pos hN j k := by
  exact trace_path_recenter h pos hN (P.path i) (P.path j) (P.ev i j) (P.ev i k)
    (P.shift i j) (P.mem i j) (P.mem i k) (P.change i j)
    ((P.coord i j j).trans (P.zero j)) _ (P.mem j k) (P.coord i j k)

end TracePathAtlas
end
end Q484.Crystal
