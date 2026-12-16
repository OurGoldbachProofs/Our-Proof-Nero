import Q473Plus.Effect.TupleThreshold
namespace Q473Plus.Effect
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem affine_point (I : Ideal R) [I.IsMaximal] :
    ∃ f : R →ₐ[K] Ω, RingHom.ker f.toRingHom = I := by
  letI := Ideal.Quotient.field I
  haveI : Module.Finite K (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing K _
  let g : (R ⧸ I) →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ K I),?_⟩
  ext x
  rw [RingHom.mem_ker]
  change g (Ideal.Quotient.mk I x) = 0 ↔ _
  rw [map_eq_zero_iff g (show Function.Injective g from g.injective),Ideal.Quotient.eq_zero_iff_mem]

theorem affine_separates [IsReduced R] (u : R) (h : ∀ f : R →ₐ[K] Ω, f u = 0) :
    u = 0 := by
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  have hu : u ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson,Ideal.mem_sInf]
    intro I hi
    haveI : I.IsMaximal := hi.2
    obtain ⟨f,hf⟩ := affine_point (K := K) Ω I
    rw [← hf]
    exact RingHom.mem_ker.mpr (h f)
  rw [← Ideal.radical_eq_jacobson] at hu
  obtain ⟨n,hn⟩ := hu
  exact isNilpotent_iff_eq_zero.mp ⟨n,Ideal.mem_bot.mp hn⟩
end Q473Plus.Effect
