import Mathlib

namespace Q484.Curve
open Filter Topology MvPolynomial
noncomputable section
variable {F R L : Type*} [Field F] [CommRing R] [Algebra F R]
    [Field L] [TopologicalSpace L] [Algebra F L]

private theorem arcFactor {n : ℕ} (p : MvPolynomial (Fin n) F →ₐ[F] R)
    (hp : Function.Surjective p) (e : MvPolynomial (Fin n) F →ₐ[F] L)
    (h : RingHom.ker p.toRingHom ≤ RingHom.ker e.toRingHom) :
    ∃ f : R →ₐ[F] L, ∀ a, f (p a) = e a := by
  let g := p.toRingHom.liftOfSurjective hp ⟨e.toRingHom,h⟩
  have hg (a) : g (p a) = e a :=
    RingHom.liftOfSurjective_comp_apply p.toRingHom hp ⟨e.toRingHom,h⟩ a
  refine ⟨{ g with commutes' := ?_ },hg⟩
  intro c
  change g (algebraMap F R c) = algebraMap F L c
  rw [← p.commutes c,hg,e.commutes]

set_option maxHeartbeats 800000 in
theorem arcGermLift [Algebra.FiniteType F R] (φ : R →+* Germ (𝓝 (0 : L)) L)
    (hc : ∀ a : F, φ (algebraMap F R a) = ↑(fun _ : L => algebraMap F L a)) :
    ∃ x : L → R →ₐ[F] L, ∀ a, (↑(fun z => x z a) : Germ (𝓝 (0 : L)) L) = φ a := by
  classical
  have fp : Algebra.FinitePresentation F R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n,p,hp,S,hS⟩ := fp.out
  have rep (i : Fin n) : ∃ f : L → L, (↑f : Germ (𝓝 (0 : L)) L) = φ (p (X i)) := by
    induction φ (p (X i)) using Germ.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  choose f hf using rep
  let e : L → MvPolynomial (Fin n) F →ₐ[F] L := fun z => aeval (fun i => f i z)
  have he (a) : (↑(fun z => e z a) : Germ (𝓝 (0 : L)) L) = φ (p a) := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      change (↑(fun z => e z (algebraMap F _ c)) : Germ (𝓝 (0 : L)) L) =
        φ (p (algebraMap F _ c))
      simp only [AlgHom.commutes,hc]
    | add a b ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    | mul_X a i ha =>
      have hi : (↑(fun z => e z (X i)) : Germ (𝓝 (0 : L)) L) = φ (p (X i)) := by
        simp only [e,aeval_X]
        exact hf i
      simp only [map_mul]
      exact congrArg₂ (· * ·) ha hi
  have rel (a : ↥S) : ∀ᶠ z in 𝓝 (0 : L), e z a.val = 0 := by
    have hm : a.val ∈ RingHom.ker p.toRingHom := by
      rw [← hS]
      exact Ideal.subset_span a.property
    have hz : p a.val = 0 := hm
    have h := he a.val
    rw [hz,map_zero] at h
    exact Germ.coe_eq.mp (show (↑(fun z => e z a.val) : Germ (𝓝 (0 : L)) L) =
      ↑(fun _ : L => (0 : L)) from h)
  have good : ∀ᶠ z in 𝓝 (0 : L), ∃ y : R →ₐ[F] L, ∀ a, y (p a) = e z a := by
    filter_upwards [eventually_all.mpr rel] with z hz
    apply arcFactor p hp (e z)
    rw [← hS]
    exact Ideal.span_le.mpr (fun a ha => hz ⟨a,ha⟩)
  obtain ⟨y₀,_⟩ := good.self_of_nhds
  let x := fun z => if h : ∃ y : R →ₐ[F] L, ∀ a, y (p a) = e z a then h.choose else y₀
  refine ⟨x,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := hp a
  rw [← he]
  apply Germ.coe_eq.mpr
  filter_upwards [good] with z hz
  unfold x
  rw [dite_eq_left hz]
  exact hz.choose_spec b

@[instance_reducible] def arcGermAlgebra (F L : Type*) [Field F] [Field L] [TopologicalSpace L] [Algebra F L] :
    Algebra F (Germ (𝓝 (0 : L)) L) :=
  ((Germ.coeRingHom (𝓝 (0 : L))).comp ((Pi.constRingHom L L).comp (algebraMap F L))).toAlgebra

attribute [local instance] arcGermAlgebra

theorem arcGermLiftAlgHom [Algebra.FiniteType F R] (φ : R →ₐ[F] Germ (𝓝 (0 : L)) L) :
    ∃ x : L → R →ₐ[F] L, ∀ a, (↑(fun z => x z a) : Germ (𝓝 (0 : L)) L) = φ a :=
  arcGermLift φ.toRingHom (fun a : F => φ.commutes a)

end
end Q484.Curve
