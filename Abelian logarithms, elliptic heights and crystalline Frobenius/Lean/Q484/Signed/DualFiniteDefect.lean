import Q484.Signed.CharacterTarget
import Q484.Signed.SelmerDual

namespace Q484.Signed

/-- Finite kernel and cokernel of the rational-circle dual imply finite
cokernel and kernel of the original homomorphism, in reverse order. -/
theorem dual_finite_defect {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B)
    (hk : Finite (selmerDual (AddCircle (1 : ℚ)) f).ker)
    (hc : Finite ((A →+ AddCircle (1 : ℚ)) ⧸ (selmerDual (AddCircle (1 : ℚ)) f).range)) :
    Finite f.ker ∧ Finite (B ⧸ f.range) := by
  let D := AddCircle (1 : ℚ)
  let d := selmerDual D f
  constructor
  · let r := selmerDual D f.ker.subtype
    have hr : d.range ≤ r.ker := by
      rintro _ ⟨χ, rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      ext a
      change χ (f a.val) = 0
      rw [AddMonoidHom.mem_ker.mp a.property, map_zero]
    let u := QuotientAddGroup.lift d.range r hr
    have hs : Function.Surjective u := by
      let _ : DivisibleBy D ℤ := characterTargetDivisible
      intro χ
      obtain ⟨ψ, hψ⟩ := selmerDual_surjective D f.ker.subtype
        (fun _ _ h => Subtype.ext h) χ
      exact ⟨QuotientAddGroup.mk' d.range ψ, hψ⟩
    let _ : Finite (f.ker →+ D) := Finite.of_surjective u hs
    exact finite_of_finite_dual (AddMonoidHom.id (f.ker →+ D))
      characterTargetSeparates characterTargetFinite
  · let π := QuotientAddGroup.mk' f.range
    have hm (χ : (B ⧸ f.range) →+ D) : χ.comp π ∈ d.ker := by
      apply AddMonoidHom.mem_ker.mpr
      ext a
      change χ (π (f a)) = 0
      have hz : π (f a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
      rw [hz, map_zero]
    let u : ((B ⧸ f.range) →+ D) → d.ker := fun χ => ⟨χ.comp π, hm χ⟩
    have hu : Function.Injective u := by
      intro χ ψ h
      apply AddMonoidHom.ext
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective f.range y
      exact DFunLike.congr_fun (congrArg Subtype.val h) b
    let _ : Finite ((B ⧸ f.range) →+ D) := Finite.of_injective u hu
    exact finite_of_finite_dual (AddMonoidHom.id ((B ⧸ f.range) →+ D))
      characterTargetSeparates characterTargetFinite

end Q484.Signed
