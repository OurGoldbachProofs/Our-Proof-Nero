import Q484.Signed.CyclotomicConj
import Q484.Signed.KummerLayerModel

namespace Q484.Signed
noncomputable section

variable (p : ℕ) {D : Type*} [Group D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace D] [ContinuousMul D] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul D L] [∀ i, (tower i).Normal]
    (γ : D) (n : ℕ)

def cyclotomicLayerCochain : kummerLayerZ p tower L n →+ kummerLayerZ p tower L n where
  toFun c := by
    refine ⟨fun g => γ • c.val (signedConj (tower n) γ g),?_,?_,?_⟩
    · intro g
      rw [smul_comm (p^n) γ,c.property.1,smul_zero]
    · intro g h
      have hm : signedConj (tower n) γ (g*h) =
          signedConj (tower n) γ g * signedConj (tower n) γ h := by
        apply Subtype.ext
        change γ⁻¹ * (g.val * h.val) * γ =
          (γ⁻¹ * g.val * γ) * (γ⁻¹ * h.val * γ)
        group
      have hg : γ * (signedConj (tower n) γ g).val = g.val * γ := by
        change γ * (γ⁻¹ * g.val * γ) = g.val * γ
        group
      change γ • c.val (signedConj (tower n) γ (g*h)) = γ • c.val (signedConj (tower n) γ g) + g.val • γ • c.val (signedConj (tower n) γ h)
      rw [hm,c.property.2.1,smul_add,← mul_smul,hg,mul_smul]
    · have cont : Continuous (signedConj (tower n) γ) :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      exact continuous_const.smul (c.property.2.2.comp cont)
  map_zero' := by
    apply Subtype.ext
    funext g
    exact smul_zero γ
  map_add' c d := by
    apply Subtype.ext
    funext g
    exact smul_add γ _ _

theorem cyclotomicLayerCochain_apply (c : kummerLayerZ p tower L n) (g : tower n) :
    (cyclotomicLayerCochain p tower L γ n c).val g =
      γ • c.val (signedConj (tower n) γ g) := rfl

private def layerConjMap : kummerLayer p tower L n →+ kummerLayer p tower L n :=
  QuotientAddGroup.map _ _ (cyclotomicLayerCochain p tower L γ n) (by
    rintro c ⟨y,hy,he⟩
    refine ⟨γ • y,by rw [smul_comm (p^n) γ,hy,smul_zero],fun g => ?_⟩
    have hg : γ * (signedConj (tower n) γ g).val = g.val * γ := by
      change γ * (γ⁻¹ * g.val * γ) = g.val * γ
      group
    change γ • c.val (signedConj (tower n) γ g) = _
    rw [he,smul_sub,← mul_smul,hg,mul_smul])

private theorem layerConjMap_cancel (x : kummerLayer p tower L n) :
    layerConjMap p tower L γ n (layerConjMap p tower L γ⁻¹ n x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have he : cyclotomicLayerCochain p tower L γ n
        (cyclotomicLayerCochain p tower L γ⁻¹ n c) = c := by
      apply Subtype.ext
      funext g
      rw [cyclotomicLayerCochain_apply,cyclotomicLayerCochain_apply,
        signedConj_cancel,smul_inv_smul]
    exact congrArg (QuotientAddGroup.mk' (kummerLayerB p tower L n)) he

def cyclotomicLayerConj : kummerLayer p tower L n ≃+ kummerLayer p tower L n where
  toFun := layerConjMap p tower L γ n
  invFun := layerConjMap p tower L γ⁻¹ n
  left_inv x := by simpa only [inv_inv] using layerConjMap_cancel p tower L γ⁻¹ n x
  right_inv := layerConjMap_cancel p tower L γ n
  map_add' := map_add (layerConjMap p tower L γ n)

theorem cyclotomicLayerConj_mk (c : kummerLayerZ p tower L n) :
    cyclotomicLayerConj p tower L γ n (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (cyclotomicLayerCochain p tower L γ n c) := rfl

theorem cyclotomicLayerConj_repr (c : D → L)
    (h : (fun g : tower n => c g.val) ∈ kummerLayerZ p tower L n) :
    cyclotomicLayerConj p tower L γ n (kummerLayerRepr p tower L n c) =
      kummerLayerRepr p tower L n (fun g => γ • c (γ⁻¹ * g * γ)) := by
  have hc : (fun g : tower n => γ • c (γ⁻¹ * g.val * γ)) ∈ kummerLayerZ p tower L n :=
    (cyclotomicLayerCochain p tower L γ n ⟨_,h⟩).property
  rw [kummerLayerRepr,dite_eq_left h,kummerLayerRepr,dite_eq_left hc]
  rfl

theorem cyclotomicLayerConj_up (hd : Antitone tower) (m : ℕ) (h : n ≤ m)
    (x : kummerLayer p tower L n) :
    cyclotomicLayerConj p tower L γ m (kummerLayerUp p tower L hd n m h x) =
      kummerLayerUp p tower L hd n m h (cyclotomicLayerConj p tower L γ n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c => rfl

end
end Q484.Signed
