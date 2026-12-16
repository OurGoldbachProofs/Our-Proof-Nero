import Q484.Signed.SelmerGamma
import Q484.Signed.KummerDualBase

namespace Q484.Signed

section
variable {B : Type*} [AddCommGroup B]

def discreteGenerator (γ : B ≃+ B) : B →+ B :=
  γ.symm.toAddMonoidHom - AddMonoidHom.id B

/- The evaluation pairing is invariant under simultaneous action.
   Thus γ−1 on characters is pullback by γ⁻¹−1 on the discrete group. -/
theorem dualGenerator_eq {p : ℕ} [Fact p.Prime] [Module ℤ_[p] (KummerChar B)]
    (γ : B ≃+ B) (E : KummerChar B →ₗ[ℤ_[p]] KummerChar B)
    (h : ∀ χ b, E χ (γ b) + χ (γ b) = χ b) :
    ∀ χ, E χ = χ.comp (discreteGenerator γ) := by
  intro χ
  ext b
  change E χ b = χ (γ.symm b - b)
  rw [map_sub, eq_sub_iff_add_eq]
  simpa only [γ.apply_symm_apply] using h χ (γ.symm b)

end

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal] (γ : G)

theorem signedConj_cancel (n : N) : signedConj N γ⁻¹ (signedConj N γ n) = n := by
  apply Subtype.ext
  change (γ⁻¹)⁻¹ * (γ⁻¹ * (n : G) * γ) * γ⁻¹ = (n : G)
  group

theorem signed_inverse_generator
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range)) (σ : B ≃+ B)
    (hσ : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (σ ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n))) :
    ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (discreteGenerator σ ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ⁻¹ • b (signedConj N γ⁻¹ n) - b n) := by
  intro b hb
  let y : B := ⟨QuotientAddGroup.mk b, hb⟩
  have hi : (σ.symm y).val =
      QuotientAddGroup.mk (fun n : N => γ⁻¹ • b (signedConj N γ⁻¹ n)) := by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective
      (signedCoboundary N M).range (σ.symm y).val
    change QuotientAddGroup.mk c = (σ.symm y).val at hc
    have hm : QuotientAddGroup.mk c ∈ B := hc.symm ▸ (σ.symm y).property
    have he := hσ c hm
    rw [show (⟨QuotientAddGroup.mk c, hm⟩ : B) = σ.symm y from Subtype.ext hc,
      σ.apply_symm_apply] at he
    let t : (N → M) →+ (N → M) :=
      { toFun := fun v n => γ⁻¹ • v (signedConj N γ⁻¹ n)
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp [smul_add] }
    let F := QuotientAddGroup.map (signedCoboundary N M).range
      (signedCoboundary N M).range t (by
        rintro _ ⟨m, rfl⟩
        refine ⟨γ⁻¹ • m, ?_⟩
        funext n
        change (n : G) • γ⁻¹ • m - γ⁻¹ • m =
          γ⁻¹ • (((γ⁻¹)⁻¹ * (n : G) * γ⁻¹) • m - m)
        rw [smul_sub, ← mul_smul, ← mul_smul]
        congr 2
        group)
    have ht := congrArg F he.symm
    change QuotientAddGroup.mk (fun n : N => γ⁻¹ • γ • c
        (signedConj N γ (signedConj N γ⁻¹ n))) =
      QuotientAddGroup.mk (fun n : N => γ⁻¹ • b (signedConj N γ⁻¹ n)) at ht
    have hcancel (n : N) : signedConj N γ (signedConj N γ⁻¹ n) = n := by
      simpa using signedConj_cancel N γ⁻¹ n
    simpa only [hcancel, inv_smul_smul, hc] using ht
  change (σ.symm y).val - y.val = _
  rw [hi]
  rfl

end Q484.Signed
