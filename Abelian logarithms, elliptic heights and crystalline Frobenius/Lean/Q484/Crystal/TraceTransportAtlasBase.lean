import Q484.Crystal.TraceTransportGraphBase
import Q484.Crystal.TraceTransportPathAtlas

namespace Q484.Crystal.TracePathAtlas
open Polynomial KaehlerDifferential
variable {R A A' B : Type*} [CommRing R] [CommRing A] [CommRing A'] [CommRing B]
  [Algebra R A] [Algebra R A'] [Algebra R B] {I : Ideal A} {I' : Ideal A'}
  {N : ℕ} {J J' : Type*}
  (P : TracePathAtlas R A B I N J) (Q : TracePathAtlas R A' B I' N J')
  (h : DividedPowers I) (k : DividedPowers I') (pos : 0 < N)
  (hN : (N : A) = 0) (hN' : (N : A') = 0)
  (f : A →ₐ[R] A') (hf : h.IsDPMorphism k f.toRingHom)
  (l : J → J')
  (paths : ∀ i, (traceTruncBase N f).comp (P.path i) = Q.path (l i))
  (coords : ∀ i j, f (P.ev i j (AdjoinRoot.root _)) = Q.ev (l i) (l j) (AdjoinRoot.root _))

include hf paths coords in
theorem base_integral (i j : J) (w : Ω[B⁄R]) :
    Q.integral k pos hN' (l i) (l j) w = f (P.integral h pos hN i j w) := by
  have e := trace_path_integral_base h k pos hN hN' f (traceTruncBase N f) hf
    (trace_trunc_base_c N f) (trace_trunc_base_x N f) I.zero_mem (P.mem i j) (P.path i) w
  rw [paths,coords,map_zero] at e
  exact e.symm

end Q484.Crystal.TracePathAtlas
