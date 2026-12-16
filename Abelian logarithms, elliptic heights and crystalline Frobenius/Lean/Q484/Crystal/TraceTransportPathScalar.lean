import Q484.Crystal.TraceTransportAtlasRestriction

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R R' A A' B B' : Type*}
  [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra R R'] [Algebra R A] [Algebra R A'] [Algebra R' A'] [IsScalarTower R R' A']
  [Algebra R B] [Algebra R B'] [Algebra R' B'] [IsScalarTower R R' B']
  {I : Ideal A} {I' : Ideal A'} {N : ℕ} {L J : Type*}

theorem trace_path_integral_scalar_pair (k : DividedPowers I') (pos : 0 < N)
    (hN' : (N : A') = 0) (b : B →ₐ[R] B') (v : B' →ₐ[R'] AdjoinRoot (X^N : A'[X]))
    (s t : A') (x y : B) :
    tracePathIntegral k pos hN' ((v.restrictScalars R).comp b) s t (x • D R B y) =
      tracePathIntegral k pos hN' v s t (b x • D R' B' (b y)) := by
  simp only [tracePathIntegral, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    trace_trunc_form_pair, AlgHom.comp_apply]
  rfl

namespace TracePathAtlas
variable (P : TracePathAtlas R A B I N L) (Q : TracePathAtlas R' A' B' I' N J)
    (h : DividedPowers I) (k : DividedPowers I')
    (pos : 0 < N) (hN : (N : A) = 0) (hN' : (N : A') = 0)
    (f : A →ₐ[R] A') (hf : h.IsDPMorphism k f.toRingHom) (l : L → J)

include hf in
theorem scalar_integral_pair (b : B →ₐ[R] B')
    (paths : ∀ i, (traceTruncBase N f).comp (P.path i) =
      ((Q.path (l i)).restrictScalars R).comp b)
    (coords : ∀ i j, f (P.ev i j (AdjoinRoot.root _)) = Q.ev (l i) (l j) (AdjoinRoot.root _))
    (i j : L) (x y : B) :
    Q.integral k pos hN' (l i) (l j) (b x • D R' B' (b y)) =
      f (P.integral h pos hN i j (x • D R B y)) := by
  unfold integral
  rw [trace_path_integral_base h k pos hN hN' f (traceTruncBase N f) hf
    (trace_trunc_base_c N f) (trace_trunc_base_x N f) I.zero_mem (P.mem i j),
    paths, coords, map_zero,trace_path_integral_scalar_pair]

variable [Algebra B B'] [IsScalarTower R B B']

include hf in
theorem scalar_integral
    (paths : ∀ i, (traceTruncBase N f).comp (P.path i) =
      ((Q.path (l i)).restrictScalars R).comp (IsScalarTower.toAlgHom R B B'))
    (coords : ∀ i j, f (P.ev i j (AdjoinRoot.root _)) = Q.ev (l i) (l j) (AdjoinRoot.root _))
    (i j : L) (w : Ω[B⁄R]) :
    Q.integral k pos hN' (l i) (l j) (KaehlerDifferential.map R R' B B' w) =
      f (P.integral h pos hN i j w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B,
      Q.integral k pos hN' (l i) (l j) (KaehlerDifferential.map R R' B B' (c • w)) =
        f (P.integral h pos hN i j (c • w)) by simpa using this 1
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro x
    rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul B' x]
    exact P.scalar_integral_pair Q h k pos hN hN' f hf l
      (IsScalarTower.toAlgHom R B B') paths coords i j x y
  | zero => simp
  | add x y _ _ hx hy => intro c; simp only [smul_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

end TracePathAtlas
end Q484.Crystal
