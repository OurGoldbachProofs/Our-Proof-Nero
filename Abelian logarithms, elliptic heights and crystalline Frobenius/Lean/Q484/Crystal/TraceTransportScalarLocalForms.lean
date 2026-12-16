import Q484.Crystal.TraceTransportPathScalarLocal

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] {N : ℕ}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "T'" => AdjoinRoot (X^N : A'[X])

theorem trace_scalar_of_pair {R' B B' : Type*} [CommRing R'] [CommRing B] [CommRing B']
    [Algebra R R'] [Algebra R B] [Algebra R B'] [Algebra R' B'] [Algebra B B']
    [IsScalarTower R B B'] [IsScalarTower R R' B'] [Algebra R' A']
    (F : A →ₐ[R] A') (p : Ω[B⁄R] →ₗ[R] A) (q : Ω[B'⁄R'] →ₗ[R'] A')
    (pair : ∀ x y, q (algebraMap B B' x • D R' B' (algebraMap B B' y)) =
      F (p (x • D R B y))) (w : Ω[B⁄R]) :
    q (KaehlerDifferential.map R R' B B' w) = F (p w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B, q (KaehlerDifferential.map R R' B B' (c • w)) = F (p (c • w)) by
    simpa using this 1
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro x
    rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul B' x,pair]
  | zero => simp
  | add x y _ _ hx hy => intro c; simp only [smul_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

variable {R' C' : Type*} [CommRing R'] [CommRing C']
    [Algebra R R'] [Algebra R' A'] [IsScalarTower R R' A']
    [Algebra R C'] [Algebra R' C'] [IsScalarTower R R' C']
    {I : Ideal A} {I' : Ideal A'}

set_option maxHeartbeats 1200000 in
theorem trace_path_scalar_local_forms (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (k : DividedPowers I') (pos : 0 < N)
    (hN : (N : A) = 0) (hN' : (N : A') = 0)
    [Algebra C C'] [IsScalarTower R C C'] (F : A →ₐ[R] A') (hF : h.IsDPMorphism k F.toRingHom)
    (u : C →ₐ[R] T) (v : C' →ₐ[R'] T')
    (s t : T →ₐ[A] A) (s' t' : T' →ₐ[A'] A')
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s' (AdjoinRoot.root _) = 0) (ht' : t' (AdjoinRoot.root _) ∈ I')
    (start : ∀ z, F (s (u z)) = s' (v (algebraMap C C' z)))
    (finish : ∀ z, F (t (u z)) = t' (v (algebraMap C C' z))) (w : Ω[C⁄R]) :
    tracePathIntegral k pos hN' v 0 (t' (AdjoinRoot.root _))
      (KaehlerDifferential.map R R' C C' w) =
    F (tracePathIntegral h pos hN u 0 (t (AdjoinRoot.root _)) w) :=
  trace_scalar_of_pair F (tracePathIntegral h pos hN u 0 (t (AdjoinRoot.root _)))
    (tracePathIntegral k pos hN' v 0 (t' (AdjoinRoot.root _)))
    (trace_path_scalar_local W C h k pos hN hN' F hF (IsScalarTower.toAlgHom R C C')
      u v s t s' t' hs ht hs' ht' start finish) w

end Q484.Crystal
