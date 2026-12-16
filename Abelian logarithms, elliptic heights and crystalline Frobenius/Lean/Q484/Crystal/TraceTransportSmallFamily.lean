import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportOverlapLocalization

namespace Q484.Crystal
open WeierstrassCurve
variable {R : Type*} [CommRing R]

private theorem trace_small_away {B U T S : Type*}
    [CommRing B] [CommRing U] [CommRing T] [CommRing S]
    [Algebra R B] [Algebra R U] [Algebra R T] [Algebra R S]
    [Algebra B T] [Algebra U S] [IsScalarTower R B T] [IsScalarTower R U S]
    (ε : R) (hε : ε^2 = 0) (y : B) (u : U)
    [IsLocalization.Away y T] [IsLocalization.Away u S]
    (f : B →ₐ[R] U)
    (hy : let q := Ideal.Quotient.mk ((Ideal.span {ε}).map (algebraMap R U))
          q (f y) = q (u^1)) :
    ∃ g : T →ₐ[R] S, ∀ x, g (algebraMap B T x) = algebraMap U S (f x) := by
  have hm := Ideal.Quotient.eq.mp hy
  rw [Ideal.map_span, Set.image_singleton, pow_one, Ideal.mem_span_singleton] at hm
  obtain ⟨d,hd⟩ := hm
  have hn : IsNilpotent (algebraMap U S (f y) - algebraMap U S u) := by
    refine ⟨2, ?_⟩
    rw [← map_sub, ← map_pow, hd, mul_pow, ← map_pow, hε, map_zero, zero_mul, map_zero]
  have hu : IsUnit (algebraMap U S u) :=
    IsLocalization.map_units S (⟨u,1,pow_one _⟩ : Submonoid.powers u)
  let i := (IsScalarTower.toAlgHom R U S).comp f
  have hi : IsUnit (i y) := by
    change IsUnit (algebraMap U S (f y))
    simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hu (mul_comm _ _)
  refine ⟨IsLocalization.Away.liftAlgHom y hi, fun x => ?_⟩
  change (IsLocalization.Away.liftAlgHom y hi : T →ₐ[R] S) (algebraMap B T x) = i x
  simp

variable (A W : WeierstrassCurve.Affine R) (ε : R)
local notation "L₀" => TraceFrobU (Ideal.span (Singleton.singleton ε : Set R)) A W 1
local notation "M₀" => TraceFrobV (Ideal.span (Singleton.singleton ε : Set R)) A W 1
local notation "S₀" => pdAffineIntersection A
local notation "T₀" => pdAffineIntersection W

set_option maxHeartbeats 3500000 in
theorem trace_transport_small_family (hε : ε^2 = 0) :
    letI := traceTransportOverlapAlgebra A
    letI := traceTransportOverlapAlgebra W
    ∃ (fU : L₀ → W.CoordinateRing →ₐ[R] A.CoordinateRing)
      (fV : M₀ → pdInfinityRing W →ₐ[R] pdInfinityRing A)
      (fT : L₀ ⊕ M₀ → T₀ →ₐ[R] S₀),
      (∀ i, fU i (traceFrobX W) = i.val.1 ∧ fU i (traceFrobY W) = i.val.2) ∧
      (∀ i, fV i (traceFrobT W) = i.val.1 ∧ fV i (traceFrobZ W) = i.val.2) ∧
      (∀ i x, fT (.inl i) (algebraMap W.CoordinateRing T₀ x) =
        algebraMap A.CoordinateRing S₀ (fU i x)) ∧
      (∀ i x, fT (.inr i) (algebraMap (pdInfinityRing W) T₀ x) =
        algebraMap (pdInfinityRing A) S₀ (fV i x)) := by
  letI := traceTransportOverlapAlgebra A
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower A
  letI := trace_transport_overlap_tower W
  letI := trace_transport_overlap_localization A
  letI := trace_transport_overlap_localization W
  choose fU hx hy using fun i : L₀ => trace_transport_u_lift W i.val.1 i.val.2 i.property.1
  have inf (i : M₀) : pdInfinityEq W i.val.1 i.val.2 = 0 := by
    simpa only [pdInfinityEq, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      Algebra.algebraMap_self_apply] using i.property.1
  choose fV ht hz using fun i : M₀ => trace_infinity_point W i.val.1 i.val.2 (inf i)
  choose gU lf using fun i : L₀ =>
    trace_small_away (T := T₀) (S := S₀) ε hε (traceFrobY W) (traceFrobY A) (fU i)
      (by dsimp only [traceFrobY]; rw [hy]; exact i.property.2.2)
  choose gV rf using fun i : M₀ =>
    trace_small_away (T := T₀) (S := S₀) ε hε (traceFrobZ W) (traceFrobZ A) (fV i)
      (by dsimp only [traceFrobZ]; rw [hz]; exact i.property.2.2)
  exact ⟨fU,fV,Sum.elim gU gV,fun i => ⟨hx i,hy i⟩,fun i => ⟨ht i,hz i⟩,lf,rf⟩

end Q484.Crystal


