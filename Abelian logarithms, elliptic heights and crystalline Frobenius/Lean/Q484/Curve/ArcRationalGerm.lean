import Q484.Curve.AffineGerm
namespace Q484.Curve
open Polynomial Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L]
  [Algebra F K] [Algebra F L]

theorem arc_rational_germ (e : K →ₐ[F] L) (t : K) (ht : Transcendental F t) :
    let E := IntermediateField.adjoin F ({t} : Set K)
    ∃ φ : E →+* Germ (𝓝 (0 : L)) L,
      φ ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩ =
        ↑(fun z : L => e t + z) ∧
      ∀ a : F, φ (algebraMap F E a) = ↑(fun _ : L => algebraMap F L a) := by
  let E := IntermediateField.adjoin F ({t} : Set K)
  let u : E := ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩
  letI : Algebra F[X] E := (aeval u : F[X] →ₐ[F] E).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap F[X] E) := by
    have hu : Transcendental F u := fun h => ht (h.algHom E.val)
    exact transcendental_iff_injective.mp hu
  letI : FaithfulSMul F[X] E := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : IsFractionRing F[X] E := by
    apply IsFractionRing.of_field
    intro x
    have rep (z : K) (hz : z ∈ IntermediateField.adjoin F ({t} : Set K)) :
        ∃ p q : F[X], aeval t q ≠ 0 ∧ z = aeval t p / aeval t q := by
      induction hz using IntermediateField.adjoin_induction with
      | mem y hy =>
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨X,1,by simp,by simp⟩
      | algebraMap c => exact ⟨C c,1,by simp,by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨p,q,hq,rfl⟩ := hy
        obtain ⟨r,s,hs,rfl⟩ := hz
        refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_⟩
        simp only [map_add,map_mul]
        field_simp
        <;> ring
      | mul y z _ _ hy hz =>
        obtain ⟨p,q,hq,rfl⟩ := hy
        obtain ⟨r,s,hs,rfl⟩ := hz
        exact ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,by rw [map_mul,map_mul,div_mul_div_comm]⟩
      | inv y _ hy =>
        obtain ⟨p,q,hq,rfl⟩ := hy
        by_cases hp : aeval t p = 0
        · exact ⟨0,1,by simp,by simp [hp]⟩
        exact ⟨q,p,hp,inv_div _ _⟩
    obtain ⟨p,q,_,h⟩ := rep x x.property
    refine ⟨p,q,?_⟩
    apply E.val.injective
    change E.val x = E.val (aeval u p / aeval u q)
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
    exact h
  let g : L → F[X] →ₐ[F] L := fun z => aeval (e t + z)
  have hg : Function.Injective (g 0) := by
    unfold g
    rw [add_zero]
    intro p q h
    rw [aeval_algHom_apply,aeval_algHom_apply] at h
    exact (transcendental_iff_injective.mp ht) (e.injective h)
  have hd (p : F[X]) : DifferentiableAt L (fun z => g z p) 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | monomial n a =>
      simp only [g, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      fun_prop
  let φ : E →+* Germ (𝓝 (0 : L)) L :=
    { toFun := fun x => ↑(fun z => affineGermEval g z x)
      map_zero' := by
        rw [← Germ.coe_zero]
        apply Germ.coe_eq.mpr
        change (fun z => affineGermEval g z (0 : E)) =ᶠ[𝓝 0] fun _ => (0 : L)
        simpa using affineGermEval_regular (K := E) g hg hd 0
      map_one' := by
        rw [← Germ.coe_one]
        apply Germ.coe_eq.mpr
        change (fun z => affineGermEval g z (1 : E)) =ᶠ[𝓝 0] fun _ => (1 : L)
        simpa using affineGermEval_regular (K := E) g hg hd 1
      map_add' := by
        intro x y
        rw [← Germ.coe_add]
        exact Germ.coe_eq.mpr (affineGermEval_add g hg hd x y)
      map_mul' := by
        intro x y
        rw [← Germ.coe_mul]
        exact Germ.coe_eq.mpr (affineGermEval_mul g hg hd x y) }
  have hφ (p : F[X]) : φ (aeval u p) = ↑(fun z : L => g z p) :=
    Germ.coe_eq.mpr (affineGermEval_regular (K := E) g hg hd p)
  refine ⟨φ,?_,?_⟩
  · simpa [u,g] using hφ X
  · intro a
    simpa [g] using hφ (C a)

end Q484.Curve
