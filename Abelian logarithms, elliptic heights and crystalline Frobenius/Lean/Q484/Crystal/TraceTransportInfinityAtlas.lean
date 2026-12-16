import Q484.Crystal.TraceTransportPairAtlas
import Q484.Crystal.TraceTransportRebase

namespace Q484.Crystal
open Polynomial WeierstrassCurve

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {I : Ideal A} {N : ℕ} {J : Type*}

theorem trace_infinity_point (W : WeierstrassCurve.Affine R) (x z : A)
    (h : pdInfinityEq W x z = 0) :
    ∃ f : pdInfinityRing W →ₐ[R] A,
      f (AdjoinRoot.of (pdInfinityPolynomial W) X) = x ∧
      f (AdjoinRoot.root (pdInfinityPolynomial W)) = z := by
  have he := (pdInfinity_eval W x z).trans h
  exact ⟨AdjoinRoot.liftAlgHom (pdInfinityPolynomial W) (aeval x) z he,
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial W) (aeval x) z he X).trans (aeval_X _),
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial W) (aeval x) z he⟩

theorem trace_infinity_ext (W : WeierstrassCurve.Affine R)
    (f g : pdInfinityRing W →ₐ[R] A)
    (hx : f (AdjoinRoot.of (pdInfinityPolynomial W) X) =
      g (AdjoinRoot.of (pdInfinityPolynomial W) X))
    (hz : f (AdjoinRoot.root (pdInfinityPolynomial W)) =
      g (AdjoinRoot.root (pdInfinityPolynomial W))) : f = g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hz

local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "s₀" => AdjoinRoot.root (X^N : A[X])

set_option maxHeartbeats 2000000 in
theorem trace_transport_infinity_atlas (W : WeierstrassCurve.Affine R)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (x z a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hz : ∀ i j, z i-z j ∈ I)
    (base : ∀ i, pdInfinityEq W (x i) (z i) = 0)
    (bez : ∀ i, a i*pdInfinityFx W (x i) (z i)+b i*pdInfinityFz W (x i) (z i) = 1) :
    let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
    let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
    ∃ P : TracePathAtlas R A (pdInfinityRing W) I N J,
      (∀ i, P.f i X₀ = x i ∧ P.f i Z₀ = z i) ∧
      (∀ i j, P.ev i j s₀ = b i*(x j-x i)-a i*(z j-z i)) ∧
      (∀ i, P.path i X₀-ι (x i) ∈ Ideal.span {s₀} ∧ P.path i Z₀-ι (z i) ∈ Ideal.span {s₀}) ∧
      ∀ i, ι (b i)*(P.path i X₀-ι (x i))-ι (a i)*(P.path i Z₀-ι (z i)) = s₀ := by
  intro X₀ Z₀
  let V := W.map (algebraMap R A)
  have he (i) : pdInfinityEq V (x i) (z i) = 0 := by
    simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using base i
  have hb (i) : a i*pdInfinityFx V (x i) (z i)+b i*pdInfinityFz V (x i) (z i) = 1 := by
    simpa only [V,pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using bez i
  choose p hp using fun i =>
    (trace_transport_trunc_plane_inf N V (x i) (z i) (a i) (b i) (he i) (hb i)).exists
  have eq (i) : pdInfinityEq W (ι (x i)+(p i).1) (ι (z i)+(p i).2) = 0 := by
    simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,← IsScalarTower.algebraMap_apply R A T] using (hp i).2.2.1
  choose f hf using fun i => trace_infinity_point W (x i) (z i) (base i)
  choose path hpath using fun i =>
    trace_infinity_point W (ι (x i)+(p i).1) (ι (z i)+(p i).2) (eq i)
  have atZero (i w) : traceTruncEval N (0 : A) (zero_pow pos.ne') (path i w) = f i w := by
    let e := traceTruncEval N (0 : A) (zero_pow pos.ne')
    have ee : (e.restrictScalars R).comp (path i) = f i := by
      apply trace_infinity_ext W
      · change e (path i X₀) = f i X₀
        simp only [X₀,e,(hpath i).1,(hf i).1,map_add,AlgHom.commutes,
          Algebra.algebraMap_self_apply,trace_trunc_eval_zero_of_mem N pos _ (hp i).1,add_zero]
      · change e (path i Z₀) = f i Z₀
        simp only [Z₀,e,(hpath i).2,(hf i).2,map_add,AlgHom.commutes,
          Algebra.algebraMap_self_apply,trace_trunc_eval_zero_of_mem N pos _ (hp i).2.1,add_zero]
    exact DFunLike.congr_fun ee w
  have hn : (N : T) = 0 := by simpa using congrArg (algebraMap A T) hN
  let atlas := tracePairAtlasWithEval pos x z a b hx hz p (fun i => ⟨(hp i).1,(hp i).2.1⟩)
    f path atZero (fun i j => trace_transport_rebase_inf N h hn V (x i) (z i) (x j) (z j)
      (a j) (b j) (hx i j) (hz i j) (he j) (hb j) (p i) (p j)
      ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩ (hp j))
    (fun i j σ ex ez => by
      apply trace_infinity_ext W
      · change σ (path j X₀) = path i X₀
        simpa only [X₀,(hpath j).1,(hpath i).1,map_add,AlgHom.commutes] using ex
      · change σ (path j Z₀) = path i Z₀
        simpa only [Z₀,(hpath j).2,(hpath i).2,map_add,AlgHom.commutes] using ez)
  refine ⟨atlas.val,?_,atlas.property.2.2,?_,?_⟩
  · rw [atlas.property.1]
    exact hf
  · intro i
    rw [atlas.property.2.1]
    simpa only [X₀,Z₀,(hpath i).1,(hpath i).2,add_sub_cancel_left] using
      And.intro (hp i).1 (hp i).2.1
  · intro i
    rw [atlas.property.2.1]
    simpa only [X₀,Z₀,(hpath i).1,(hpath i).2,add_sub_cancel_left] using (hp i).2.2.2

end Q484.Crystal

