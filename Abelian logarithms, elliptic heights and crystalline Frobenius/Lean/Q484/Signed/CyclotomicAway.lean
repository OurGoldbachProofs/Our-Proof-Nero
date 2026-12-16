import Q484.Signed.SelmerGamma
import Q484.Signed.SelmerSignedGroup

namespace Q484.Signed
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))

/-- Impose the local condition at every prolongation of each prime away from p. -/
def cyclotomicAway : AddSubgroup (N → M) where
  carrier := {b | ∀ γ : G, (fun n : N => γ • b (signedConj N γ n)) ∈ A}
  zero_mem' γ := by
    change (fun n : N => γ • (0 : M)) ∈ A
    simp only [smul_zero]
    exact A.zero_mem
  add_mem' {b c} hb hc γ := by
    simpa only [Pi.add_apply,smul_add,Pi.add_def] using A.add_mem (hb γ) (hc γ)
  neg_mem' {b} hb γ := by
    simpa only [Pi.neg_apply,smul_neg,Pi.neg_def] using A.neg_mem (hb γ)

theorem cyclotomicAway_coboundary (ha : (signedCoboundary N M).range ≤ A) :
    (signedCoboundary N M).range ≤ cyclotomicAway N A := by
  rintro _ ⟨m,rfl⟩ γ
  refine ha ⟨γ • m, ?_⟩
  funext n
  change (n : G) • γ • m - γ • m = γ • ((γ⁻¹ * n * γ) • m - m)
  rw [smul_sub,← mul_smul,← mul_smul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem cyclotomicAway_restrict (ha : (signedCoboundary N M).range ≤ A)
    (c : G → M) (hc : ∀ g h, c (g*h) = c g + g • c h)
    (h : (fun n : N => c n) ∈ A) :
    (fun n : N => c n) ∈ cyclotomicAway N A := by
  intro γ
  have hd := ha (show signedCoboundary N M (c γ) ∈ (signedCoboundary N M).range from ⟨_,rfl⟩)
  rw [← signed_conjugation_coboundary N γ c hc] at hd
  have he := A.add_mem hd h
  simpa only [Pi.add_def,sub_add_cancel] using he

theorem cyclotomicAway_conj (b : N → M) (hb : b ∈ cyclotomicAway N A) (γ : G) :
    (fun n : N => γ • b (signedConj N γ n)) ∈ cyclotomicAway N A := by
  intro δ
  have he : (fun n : N => δ • γ • b (signedConj N γ (signedConj N δ n))) =
      (fun n : N => (δ * γ) • b (signedConj N (δ * γ) n)) := by
    funext n
    rw [mul_smul]
    have eq : signedConj N γ (signedConj N δ n) = signedConj N (δ * γ) n := by
      apply Subtype.ext
      simp only [signedConj,mul_inv_rev,mul_assoc]
    rw [eq]
  exact he.symm ▸ hb (δ * γ)

end Q484.Signed
