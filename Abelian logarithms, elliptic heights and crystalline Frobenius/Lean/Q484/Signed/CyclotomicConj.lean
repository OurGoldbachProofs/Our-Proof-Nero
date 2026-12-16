import Q484.Signed.DualGenerator

namespace Q484.Signed
noncomputable section

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (M : Type*) [AddCommGroup M] [DistribMulAction G M] (γ : G)

private def conjCochain : (N → M) →+ (N → M) where
  toFun b n := γ • b (signedConj N γ n)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

private def conjQuotient :
    ((N → M) ⧸ (signedCoboundary N M).range) →+
      ((N → M) ⧸ (signedCoboundary N M).range) :=
  QuotientAddGroup.map _ _ (conjCochain N M γ) (by
    rintro _ ⟨m,rfl⟩
    refine ⟨γ • m,?_⟩
    funext n
    change (n : G) • γ • m - γ • m = γ • ((γ⁻¹ * (n : G) * γ) • m - m)
    rw [smul_sub, ← mul_smul, ← mul_smul]
    congr 2
    group)

private theorem conjQuotient_cancel (x : (N → M) ⧸ (signedCoboundary N M).range) :
    conjQuotient N M γ (conjQuotient N M γ⁻¹ x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ b =>
    have h : conjCochain N M γ (conjCochain N M γ⁻¹ b) = b := by
      funext n
      change γ • γ⁻¹ • b (signedConj N γ⁻¹ (signedConj N γ n)) = b n
      rw [signedConj_cancel,smul_inv_smul]
    exact congrArg (QuotientAddGroup.mk' (signedCoboundary N M).range) h

def cyclotomicConj :
    ((N → M) ⧸ (signedCoboundary N M).range) ≃+
      ((N → M) ⧸ (signedCoboundary N M).range) where
  toFun := conjQuotient N M γ
  invFun := conjQuotient N M γ⁻¹
  left_inv x := by simpa only [inv_inv] using conjQuotient_cancel N M γ⁻¹ x
  right_inv := conjQuotient_cancel N M γ
  map_add' := map_add (conjQuotient N M γ)

theorem cyclotomicConj_mk (b : N → M) :
    cyclotomicConj N M γ (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n)) := rfl

theorem cyclotomicConj_symm :
    (cyclotomicConj N M γ).symm = cyclotomicConj N M γ⁻¹ := by
  apply AddEquiv.ext
  intro x
  rfl

end
end Q484.Signed
