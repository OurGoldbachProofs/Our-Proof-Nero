import Q484.Crystal.TraceTransportOverlapTower

namespace Q484.Crystal
noncomputable section
variable {R : Type*} [CommRing R] {B C : Type*} [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C]

def traceScalarAlgebra (f : B →ₐ[R] C) : Algebra B C := f.toRingHom.toAlgebra

theorem trace_scalar_tower (f : B →ₐ[R] C) :
    letI := traceScalarAlgebra f
    IsScalarTower R B C := by
  letI := traceScalarAlgebra f
  exact IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm

theorem trace_scalar_apply (f : B →ₐ[R] C) (x : B) :
    letI := traceScalarAlgebra f
    algebraMap B C x = f x := rfl

variable {S : Type*} [CommRing S] [Algebra R S]
    {W : WeierstrassCurve.Affine R} {V : WeierstrassCurve.Affine S}

theorem trace_scalar_ring_squares
    (f : W.CoordinateRing →ₐ[R] V.CoordinateRing)
    (g : pdInfinityRing W →ₐ[R] pdInfinityRing V)
    (h : pdAffineIntersection W →ₐ[R] pdAffineIntersection V)
    (hl : ∀ a, h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
      algebraMap V.CoordinateRing (pdAffineIntersection V) (f a))
    (hr : ∀ b, h (traceTransportOverlapMap W b) = traceTransportOverlapMap V (g b)) :
    letI := traceTransportOverlapAlgebra W
    letI := traceTransportOverlapAlgebra V
    letI := traceScalarAlgebra f
    letI := traceScalarAlgebra g
    letI := traceScalarAlgebra h
    IsScalarTower R W.CoordinateRing V.CoordinateRing ∧
    IsScalarTower R (pdInfinityRing W) (pdInfinityRing V) ∧
    IsScalarTower R (pdAffineIntersection W) (pdAffineIntersection V) ∧
    (∀ a, algebraMap (pdAffineIntersection W) (pdAffineIntersection V)
      (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
      algebraMap V.CoordinateRing (pdAffineIntersection V)
        (algebraMap W.CoordinateRing V.CoordinateRing a)) ∧
    ∀ b, algebraMap (pdAffineIntersection W) (pdAffineIntersection V)
      (algebraMap (pdInfinityRing W) (pdAffineIntersection W) b) =
      algebraMap (pdInfinityRing V) (pdAffineIntersection V)
        (algebraMap (pdInfinityRing W) (pdInfinityRing V) b) :=
  ⟨trace_scalar_tower f,trace_scalar_tower g,trace_scalar_tower h,hl,hr⟩

end
end Q484.Crystal
