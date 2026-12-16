import Q484.Crystal.TraceTransportPathCompose
import Q484.Crystal.TraceTransportPathTriangleLocal
import Q484.Crystal.TraceTransportTruncEval

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B U S : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing S]
  [Algebra R B] [Algebra R U] [Algebra R S] {L J D : Type*}
  {E : PrimitiveSystem R B U L} {F : PrimitiveSystem R U S J} {G : PrimitiveSystem R B S D}
  {I : Ideal U} {K : Ideal S} {h : DividedPowers I} {d : DividedPowers K}
  {N : ℕ} {pos : 0 < N} {hN : (N : U) = 0} {hN' : (N : S) = 0}
  (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K d pos hN')
  (H : TraceChartSystem G K d pos hN')

theorem trace_path_base_endpoint (f : U →ₐ[R] S) (e : AdjoinRoot (X^N : U[X]) →ₐ[U] U) :
    ∃ a : AdjoinRoot (X^N : S[X]) →ₐ[S] S,
      a (AdjoinRoot.root _) = f (e (AdjoinRoot.root _)) ∧
      ∀ z, a (traceTruncBase N f z) = f (e z) := by
  have hn : (f (e (AdjoinRoot.root _))) ^ N = 0 := by
    rw [← map_pow, ← map_pow, trace_trunc_root_pow, map_zero, map_zero]
  let a := traceTruncEval N _ hn
  have ha : a (AdjoinRoot.root _) = f (e (AdjoinRoot.root _)) := trace_trunc_eval_root _ _ _
  refine ⟨a,ha,?_⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
      change a (traceTruncBase N f (algebraMap U _ b * AdjoinRoot.root (X^N : U[X]) ^ n)) =
        f (e (algebraMap U _ b * AdjoinRoot.root (X^N : U[X]) ^ n))
      simp only [map_mul, map_pow, trace_trunc_base_c, trace_trunc_base_x,
        AlgHom.commutes, Algebra.algebraMap_self_apply, ha]

include P Q H in
set_option maxHeartbeats 1800000 in
theorem TraceChartSystem.path_compose_equal (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing B] [IsScalarTower R W.CoordinateRing B]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) B]
    (i j : L) (k m : J) (r s : D) (hf : h.IsDPMorphism d (F.f k).toRingHom)
    (left : ∀ x, G.f r x = F.f k (E.f i x)) (right : ∀ x, G.f s x = F.f m (E.f j x))
    (w : Ω[B⁄R]) :
    G.integral r s w = (E.compose F).integral (i,k) (j,m) w := by
  obtain ⟨a,ha,ea⟩ := trace_path_base_endpoint (F.f k) (P.atlas.ev i i)
  obtain ⟨b,hb,eb⟩ := trace_path_base_endpoint (F.f k) (P.atlas.ev i j)
  have h₀ : a (AdjoinRoot.root _) = 0 := by rw [ha,P.atlas.zero,map_zero]
  have h₁ : b (AdjoinRoot.root _) ∈ K := by
    rw [hb]
    exact hf.1 (Ideal.mem_map_of_mem _ (P.atlas.mem i j))
  have tri := trace_path_triangle_local W B d pos hN'
    ((traceTruncBase N (F.f k)).comp (P.atlas.path i))
    ((Q.atlas.path k).comp (E.f j)) (H.atlas.path r)
    a b (Q.atlas.ev k k) (Q.atlas.ev k m) (H.atlas.ev r r) (H.atlas.ev r s)
    h₀ h₁ (Q.atlas.zero k) (Q.atlas.mem k m) (H.atlas.zero r) (H.atlas.mem r s)
    (fun x => by
      rw [AlgHom.comp_apply,ea,P.atlas.target,H.atlas.target,← P.ef,← H.ef,left])
    (fun x => by
      rw [AlgHom.comp_apply,eb,P.atlas.target,AlgHom.comp_apply,Q.atlas.target,← P.ef,← Q.ef])
    (fun x => by
      rw [AlgHom.comp_apply,Q.atlas.target,H.atlas.target,← Q.ef,← H.ef,right])
  rw [hb] at tri
  rw [H.ei,P.path_compose Q i j k m hf]
  exact DFunLike.congr_fun tri.symm w

end Q484.Crystal
