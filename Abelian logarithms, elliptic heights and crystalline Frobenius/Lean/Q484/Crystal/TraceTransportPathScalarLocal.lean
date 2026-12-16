import Q484.Crystal.TraceTransportPathScalar
import Q484.Crystal.TraceTransportPathUniqueLocal

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] {N : ℕ}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "T'" => AdjoinRoot (X^N : A'[X])

theorem trace_path_scalar_eval (F : A →ₐ[R] A') (s : T →ₐ[A] A) :
    ∃ e : T' →ₐ[A'] A', e (AdjoinRoot.root _) = F (s (AdjoinRoot.root _)) ∧
      ∀ z, e (traceTruncBase N F z) = F (s z) := by
  have hn : F (s (AdjoinRoot.root (X^N : A[X]))) ^ N = 0 := by
    rw [← map_pow,← map_pow,trace_trunc_root_pow,map_zero,map_zero]
  refine ⟨traceTruncEval N _ hn,trace_trunc_eval_root N _ hn,?_⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_base_mk F (traceTruncBase N F) (trace_trunc_base_c N F)
      (trace_trunc_base_x N F),trace_trunc_eval_mk,trace_trunc_eval_poly]
    exact Polynomial.eval_map_apply (p := P) F.toRingHom (s (AdjoinRoot.root _))

variable {R' C' : Type*} [CommRing R'] [CommRing C']
    [Algebra R R'] [Algebra R' A'] [IsScalarTower R R' A']
    [Algebra R C'] [Algebra R' C'] [IsScalarTower R R' C']
    {I : Ideal A} {I' : Ideal A'}

set_option maxHeartbeats 1200000 in
theorem trace_path_scalar_local (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type*) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (h : DividedPowers I) (k : DividedPowers I') (pos : 0 < N)
    (hN : (N : A) = 0) (hN' : (N : A') = 0)
    (F : A →ₐ[R] A') (hF : h.IsDPMorphism k F.toRingHom)
    (f : C →ₐ[R] C') (u : C →ₐ[R] T) (v : C' →ₐ[R'] T')
    (s t : T →ₐ[A] A) (s' t' : T' →ₐ[A'] A')
    (hs : s (AdjoinRoot.root _) = 0) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s' (AdjoinRoot.root _) = 0) (ht' : t' (AdjoinRoot.root _) ∈ I')
    (start : ∀ z, F (s (u z)) = s' (v (f z)))
    (finish : ∀ z, F (t (u z)) = t' (v (f z))) (x y : C) :
    tracePathIntegral k pos hN' v 0 (t' (AdjoinRoot.root _)) (f x • D R' C' (f y)) =
      F (tracePathIntegral h pos hN u 0 (t (AdjoinRoot.root _)) (x • D R C y)) := by
  obtain ⟨e,he,es⟩ := trace_path_scalar_eval F s
  obtain ⟨d,hd,dt⟩ := trace_path_scalar_eval F t
  have h₀ : e (AdjoinRoot.root _) = 0 := by rw [he,hs,map_zero]
  have h₁ : d (AdjoinRoot.root _) ∈ I' := by
    rw [hd]
    exact hF.1 (Ideal.mem_map_of_mem _ ht)
  have eq := trace_path_unique_local W C k pos hN' ((traceTruncBase N F).comp u)
    ((v.restrictScalars R).comp f) e d s' t' h₀ h₁ hs' ht'
    (fun z => (es (u z)).trans (start z)) (fun z => (dt (u z)).trans (finish z))
  rw [hd] at eq
  rw [trace_path_integral_base h k pos hN hN' F (traceTruncBase N F) hF
    (trace_trunc_base_c N F) (trace_trunc_base_x N F) I.zero_mem ht,
    map_zero,eq,trace_path_integral_scalar_pair]

end Q484.Crystal

