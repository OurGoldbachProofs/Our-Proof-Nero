import Q484.Crystal.KahlerSmallCover
import Q484.Crystal.TraceTransportSmallAction
import Q484.Crystal.PDLocEquation

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] {L M : Type*}
set_option maxHeartbeats 5000000
noncomputable section

structure TraceSmallCover (W A : WeierstrassCurve.Affine R)
    (fU : L → W.CoordinateRing →ₐ[R] A.CoordinateRing)
    (fV : M → pdInfinityRing W →ₐ[R] pdInfinityRing A)
    (fT : L ⊕ M → pdAffineIntersection W →ₐ[R] pdAffineIntersection A) where
  left : SmallSystem fU
  right : SmallSystem fV
  both : SmallSystem fT
  lf : ∀ i x, fT (.inl i) (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      algebraMap A.CoordinateRing (pdAffineIntersection A) (fU i x)
  rf : ∀ j y, fT (.inr j) (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) =
      algebraMap (pdInfinityRing A) (pdAffineIntersection A) (fV j y)

namespace TraceSmallCover
variable {W A : WeierstrassCurve.Affine R}
    {fU : L → W.CoordinateRing →ₐ[R] A.CoordinateRing}
    {fV : M → pdInfinityRing W →ₐ[R] pdInfinityRing A}
    {fT : L ⊕ M → pdAffineIntersection W →ₐ[R] pdAffineIntersection A}
    (P : TraceSmallCover W A fU fV fT)

def cover : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M (L ⊕ M) :=
  SmallSystem.cover P.left P.right P.both Sum.inl Sum.inr P.lf P.rf

theorem cover_left_f : P.cover.left.f = fU := P.left.agrees
theorem cover_right_f : P.cover.right.f = fV := P.right.agrees
theorem cover_both_f : P.cover.both.f = fT := P.both.agrees

variable [W.IsElliptic] [A.IsElliptic]

def coords (i : L) (j : M) : (R × R) →ₗ[R] (R × R) :=
  (traceTransportBasis A).equiv.symm.toLinearMap.comp
    ((P.cover.homologyMap i j).comp (traceTransportBasis W).equiv.toLinearMap)

def matrix (i : L) (j : M) : Matrix (Fin 2) (Fin 2) R :=
  traceTransportRowMatrix (P.coords i j)

theorem matrix_independent (i k : L) (j m : M) : P.matrix k m = P.matrix i j := by
  unfold matrix coords
  rw [P.cover.homology_independent i j k m]

end TraceSmallCover

private theorem trace_small_of_gen {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] {J : Type*} (ε : R) (he : ε ^ 2 = 0)
    (f : J → B →ₐ[R] C) (hf : ∀ i j x, f j x - f i x ∈ Ideal.span {algebraMap R C ε})
    (ω : Ω[B⁄R]) (hw : Function.Surjective fun a : B => a • ω) :
    Nonempty (SmallSystem f) := by
  have hp : algebraMap R C ε * algebraMap R C ε = 0 := by rw [← sq,← map_pow,he,map_zero]
  refine smallPrimitive f ?_ ?_ ω hw
  · intro i j k s t
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hf i j s)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hf j k t)
    rw [ha,hb,mul_mul_mul_comm,hp,zero_mul]
  · intro i j s t
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hf i j s)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hf i j t)
    rw [ha,hb,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,smul_smul,
      mul_right_comm,hp,zero_mul,zero_smul]

theorem trace_transport_small_cover (W A : WeierstrassCurve.Affine R) [W.IsElliptic]
    (ε : R) (he : ε ^ 2 = 0)
    (fU : L → W.CoordinateRing →ₐ[R] A.CoordinateRing)
    (fV : M → pdInfinityRing W →ₐ[R] pdInfinityRing A)
    (fT : L ⊕ M → pdAffineIntersection W →ₐ[R] pdAffineIntersection A)
    (lf : ∀ i x, fT (.inl i) (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      algebraMap A.CoordinateRing (pdAffineIntersection A) (fU i x))
    (rf : ∀ j y, fT (.inr j) (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) =
      algebraMap (pdInfinityRing A) (pdAffineIntersection A) (fV j y))
    (du : ∀ i j x, fU j x - fU i x ∈ Ideal.span {algebraMap R A.CoordinateRing ε})
    (dv : ∀ i j x, fV j x - fV i x ∈ Ideal.span {algebraMap R (pdInfinityRing A) ε})
    (dt : ∀ i j x, fT j x - fT i x ∈ Ideal.span {algebraMap R (pdAffineIntersection A) ε}) :
    Nonempty (TraceSmallCover W A fU fV fT) := by
  obtain ⟨ω,_,_,hu⟩ := trace_basis_u_differential W
  obtain ⟨v,_,_,hv⟩ := trace_basis_v_differential W
  obtain ⟨P⟩ := trace_small_of_gen ε he fU du ω hu.2
  obtain ⟨Q⟩ := trace_small_of_gen ε he fV dv v hv.2
  obtain ⟨F⟩ := smallWeierstrass fT ε (by rwa [← sq])
    (fun i j x => Ideal.mem_span_singleton.mp (dt i j x)) W
    (pdLocEquation W (pdAffineIntersection W))
    (pdLocGen W (pdAffineIntersection W) (Submonoid.powers (AdjoinRoot.root W.polynomial)))
  exact ⟨⟨P,Q,F,lf,rf⟩⟩

theorem trace_small_real {W A : WeierstrassCurve.Affine R} (ε : R)
    {fU : TraceFrobU (Ideal.span {ε}) A W 1 → W.CoordinateRing →ₐ[R] A.CoordinateRing}
    {fV : TraceFrobV (Ideal.span {ε}) A W 1 → pdInfinityRing W →ₐ[R] pdInfinityRing A}
    {fT : TraceFrobU (Ideal.span {ε}) A W 1 ⊕ TraceFrobV (Ideal.span {ε}) A W 1 → pdAffineIntersection W →ₐ[R] pdAffineIntersection A}
    (P : TraceSmallCover W A fU fV fT) (dt : ∀ i j x, fT j x - fT i x ∈ Ideal.span {algebraMap R (pdAffineIntersection A) ε}) :
    TraceSmallReal ε P.cover := by
  unfold TraceSmallReal
  rw [P.cover_left_f,P.cover_right_f,P.cover_both_f]
  exact ⟨P.left.pull_pair,P.right.pull_pair,P.both.integral_pair,dt⟩

end
end Q484.Crystal
