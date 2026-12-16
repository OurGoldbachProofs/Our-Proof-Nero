import Q484.Signed.CyclotomicConj
import Q484.Signed.CyclotomicCocycle
import Q484.Signed.CyclotomicAway
import Q484.Signed.CyclotomicStable

namespace Q484.Signed
variable {G M H J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup H] [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → H)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)

include hloc in
theorem cyclotomic_signed_mem (γ : G) (u : PowerSeries ℤ_[p])
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ • b (signedConj N γ n))) =
        tate (u • j) (locInf b)) :
    ∀ x, x ∈ selmerSignedGroup (cyclotomicAway N A) locInf tate col hloc →
      cyclotomicConj N M γ x ∈ selmerSignedGroup (cyclotomicAway N A) locInf tate col hloc := by
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨(fun n : N => γ • b (signedConj N γ n)), ?_, rfl⟩
  refine ⟨signed_conj_cocycle N γ b hb.1, cyclotomicAway_conj N A b hb.2.1 γ, ?_⟩
  intro j
  rw [cov b hb.1 j.val]
  exact hb.2.2 ⟨u • j.val,(LinearMap.ker col).smul_mem u j.property⟩

theorem cyclotomic_signed_stable (γ : G) (u : (PowerSeries ℤ_[p])ˣ)
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ • b (signedConj N γ n))) =
        tate (u.val • j) (locInf b)) :
    ∀ x, x ∈ selmerSignedGroup (cyclotomicAway N A) locInf tate col hloc ↔
      cyclotomicConj N M γ x ∈ selmerSignedGroup (cyclotomicAway N A) locInf tate col hloc := by
  intro x
  refine ⟨cyclotomic_signed_mem N A locInf tate col hloc γ u.val cov x, fun h => ?_⟩
  have rev : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ⁻¹ • b (signedConj N γ⁻¹ n))) =
        tate ((u⁻¹).val • j) (locInf b) := by
    intro b hb j
    have eq := cov _ (signed_conj_cocycle N γ⁻¹ b hb) ((u⁻¹).val • j)
    have cancel : (fun n : N => γ • γ⁻¹ • b (signedConj N γ⁻¹ (signedConj N γ n))) = b := by
      funext n
      have he : signedConj N γ⁻¹ (signedConj N γ n) = n := by
        apply Subtype.ext
        simp only [signedConj,inv_inv]
        group
      rw [he,smul_inv_smul]
    rw [cancel,← mul_smul,Units.mul_inv,one_smul] at eq
    exact eq.symm
  have he := cyclotomic_signed_mem N A locInf tate col hloc γ⁻¹ (u⁻¹).val rev _ h
  rw [← cyclotomicConj_symm,AddEquiv.symm_apply_apply] at he
  exact he

end Q484.Signed
