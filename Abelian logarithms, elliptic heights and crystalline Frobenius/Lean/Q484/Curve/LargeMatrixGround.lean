import Q484.Curve.RationalBlockBound
import Q484.Curve.FullMatrixSimple
import Q484.Curve.SimpleAmplification

namespace Q484.Curve
open Module

set_option maxHeartbeats 1000000 in
theorem largeMatrixGround
    {D E M : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    {g n a : ℕ} [NeZero n]
    (inc : D →ₐ[ℚ] E) (r : E →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ)
    (π : M →ₗ[ℚ] Matrix (Fin n) (Fin a) ℂ)
    (act : ∀ u x, π (u • x) = r u * π x)
    (hm : finrank ℚ M = 2*g) (hmax : g*n < a * finrank ℚ D)
    (spanD : Submodule.span ℂ (Set.range (r.comp inc)) = ⊤)
    (full : Submodule.span ℂ (Set.range π) = ⊤) :
    r.range = (r.comp inc).range ∧ g < finrank ℚ (LinearMap.range π) := by
  let S := r.range
  let U := LinearMap.range π
  letI : FiniteDimensional ℚ S :=
    Module.Finite.of_surjective r.rangeRestrict.toLinearMap (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)
  have spanS : Submodule.span ℂ (S : Set (Matrix (Fin n) (Fin n) ℂ)) = ⊤ := by
    apply top_unique
    rw [← spanD]
    apply Submodule.span_mono
    rintro _ ⟨d,rfl⟩
    exact ⟨inc d,rfl⟩
  letI : IsSimpleRing S := fullMatrixSimple S spanS
  have stable : ∀ s : S, ∀ x : U, s.val * x.val ∈ U := by
    rintro ⟨_,u,rfl⟩ ⟨_,x,rfl⟩
    exact ⟨u • x,act u x⟩
  have bound : a * finrank ℚ S ≤ finrank ℚ U * n := by
    letI := rationalBlockModule S U stable
    letI := rationalBlockTower S U stable
    exact rationalBlockBound S U stable 0 full (simpleAmplification S U)
  let ι : D →ₐ[ℚ] S := (r.comp inc).codRestrict S (fun d => ⟨inc d,rfl⟩)
  obtain ⟨bij,large⟩ := large_block_identifies_ground ι π.rangeRestrict
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) hm hmax bound
  refine ⟨le_antisymm ?_ ?_,large⟩
  · intro x hx
    obtain ⟨d,hd⟩ := bij.2 (⟨x,hx⟩ : S)
    exact ⟨d,congrArg Subtype.val hd⟩
  · rintro _ ⟨d,rfl⟩
    exact ⟨inc d,rfl⟩

end Q484.Curve

