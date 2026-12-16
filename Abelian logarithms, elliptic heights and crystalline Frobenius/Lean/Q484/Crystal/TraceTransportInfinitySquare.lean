import Q484.Crystal.TraceTransportAtlasDiff
import Q484.Crystal.TraceTransportAtlasExtension
import Q484.Crystal.TraceTransportInfinityBase

namespace Q484.Crystal
open Polynomial WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {K : Ideal S} {N : ℕ}
local notation "Cₛ" => algebraMap S (AdjoinRoot (X^N : S[X]))
local notation "s₀" => AdjoinRoot.root (X^N : S[X])

set_option maxHeartbeats 1500000 in
theorem trace_infinity_change (W : WeierstrassCurve.Affine R)
    (k : DividedPowers K) (hn : (N : S) = 0) (x z a b : S)
    (base : pdInfinityEq W x z = 0)
    (bez : a*pdInfinityFx W x z+b*pdInfinityFz W x z = 1)
    (g g' : pdInfinityRing W →ₐ[R] AdjoinRoot (X^N : S[X])) :
    let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
    let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
    (g X₀-Cₛ x ∈ Ideal.span {s₀} ∧ g Z₀-Cₛ z ∈ Ideal.span {s₀}) →
    (g' X₀-Cₛ x ∈ Ideal.span {s₀} ∧ g' Z₀-Cₛ z ∈ Ideal.span {s₀}) →
    Cₛ b*(g X₀-Cₛ x)-Cₛ a*(g Z₀-Cₛ z) = s₀ →
    ∃ σ : AdjoinRoot (X^N : S[X]) →ₐ[S] AdjoinRoot (X^N : S[X]),
      g' = (σ.restrictScalars R).comp g := by
  intro X₀ Z₀ hm hm' ht
  let V := W.map (algebraMap R S)
  have he : pdInfinityEq V x z = 0 := by
    simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using base
  have hb : a*pdInfinityFx V x z+b*pdInfinityFz V x z = 1 := by
    simpa only [V,pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using bez
  have hN : (N : AdjoinRoot (X^N : S[X])) = 0 := by simpa using congrArg Cₛ hn
  have add (r t : AdjoinRoot (X^N : S[X])) : r+(t-r) = t := by ring
  have eq (p : pdInfinityRing W →ₐ[R] AdjoinRoot (X^N : S[X])) :
      pdInfinityEq (V.map Cₛ) (Cₛ x+(p X₀-Cₛ x)) (Cₛ z+(p Z₀-Cₛ z)) = 0 := by
    rw [add,add]
    simpa only [X₀,Z₀,V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply,← IsScalarTower.algebraMap_apply R S (AdjoinRoot (X^N : S[X]))]
      using trace_infinity_image W p
  obtain ⟨ht',ex,ez⟩ := trace_transport_rebase_inf N k hN V x z x z a b
    (by rw [sub_self]; exact K.zero_mem) (by rw [sub_self]; exact K.zero_mem) he hb
    (g' X₀-Cₛ x,g' Z₀-Cₛ z) (g X₀-Cₛ x,g Z₀-Cₛ z)
    ⟨hm'.1,hm'.2,eq g'⟩ ⟨hm.1,hm.2,eq g,ht⟩
  refine ⟨traceTruncSubst N _ ht',?_⟩
  apply trace_infinity_ext W
  · simpa only [X₀,map_sub,AlgHom.commutes,add,AlgHom.comp_apply,AlgHom.restrictScalars_apply]
      using ex.symm
  · simpa only [Z₀,map_sub,AlgHom.commutes,add,AlgHom.comp_apply,AlgHom.restrictScalars_apply]
      using ez.symm

variable {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
  [Algebra U S] [IsScalarTower R U S] {L J : Type*} {I : Ideal U}
  {h : DividedPowers I} {k : DividedPowers K} {pos : 0 < N}
  {hN : (N : U) = 0} {hN' : (N : S) = 0}

set_option maxHeartbeats 2000000 in
theorem trace_infinity_square (W : WeierstrassCurve.Affine R)
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    {E : PrimitiveSystem R (pdInfinityRing W) U L} {F : PrimitiveSystem R T S J}
    (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K k pos hN')
    (l : L → J) (pd : h.IsDPMorphism k (algebraMap U S)) (a b : L → U) :
    let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
    let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
    let c := algebraMap U (AdjoinRoot (X^N : U[X]))
    (∀ i, a i*pdInfinityFx W (P.atlas.f i X₀) (P.atlas.f i Z₀)+
      b i*pdInfinityFz W (P.atlas.f i X₀) (P.atlas.f i Z₀) = 1) →
    (∀ i, c (b i)*(P.atlas.path i X₀-c (P.atlas.f i X₀))-
      c (a i)*(P.atlas.path i Z₀-c (P.atlas.f i Z₀)) = AdjoinRoot.root _) →
    (∀ i, Q.atlas.f (l i) (algebraMap (pdInfinityRing W) T X₀) = algebraMap U S (P.atlas.f i X₀) ∧
      Q.atlas.f (l i) (algebraMap (pdInfinityRing W) T Z₀) = algebraMap U S (P.atlas.f i Z₀)) →
    Nonempty (TraceChartSquare P Q l) := by
  intro X₀ Z₀ c bez coord points
  let f := IsScalarTower.toAlgHom R U S
  let r := IsScalarTower.toAlgHom R (pdInfinityRing W) T
  have square (i : L) : ∃ σ : AdjoinRoot (X^N : S[X]) →ₐ[S] AdjoinRoot (X^N : S[X]),
      (Q.atlas.path (l i)).comp r =
        (σ.restrictScalars R).comp ((traceTruncBase N f).comp (P.atlas.path i)) := by
    have base := trace_infinity_image W (f.comp (P.atlas.f i))
    have hb : f (a i)*pdInfinityFx W (f (P.atlas.f i X₀)) (f (P.atlas.f i Z₀))+
        f (b i)*pdInfinityFz W (f (P.atlas.f i X₀)) (f (P.atlas.f i Z₀)) = 1 := by
      simpa only [pdInfinityFx,pdInfinityFz,map_sub,map_add,map_mul,map_pow,map_one,
        map_ofNat,AlgHom.commutes] using congrArg f (bez i)
    have hm (w : pdInfinityRing W) :
        traceTruncBase N f (P.atlas.path i w)-Cₛ (f (P.atlas.f i w)) ∈ Ideal.span {s₀} := by
      obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (trace_atlas_diff P.atlas i w)
      rw [← trace_trunc_base_c N f,← map_sub,ht,map_mul,trace_trunc_base_x]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    refine trace_infinity_change W k hN' _ _ _ _ base hb _ _ ⟨hm X₀,hm Z₀⟩ ?_ ?_
    · have ex := trace_atlas_diff Q.atlas (l i) (algebraMap (pdInfinityRing W) T X₀)
      have ez := trace_atlas_diff Q.atlas (l i) (algebraMap (pdInfinityRing W) T Z₀)
      rw [(points i).1] at ex
      rw [(points i).2] at ez
      exact ⟨ex,ez⟩
    · simpa only [c,AlgHom.comp_apply,map_sub,map_mul,trace_trunc_base_c,trace_trunc_base_x]
        using congrArg (traceTruncBase N f) (coord i)
  choose σ hσ using square
  exact trace_chart_square_of_plane P Q l pd X₀ Z₀ a b coord points σ hσ

end Q484.Crystal
