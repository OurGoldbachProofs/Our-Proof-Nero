import Q484.Signed.SelmerCoinvBase
import Q484.Signed.DualFiniteDefect
import Q484.Signed.DefectLinearSquare

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

def groupNatural {B : Type*} [AddCommGroup B] (X : B →+ B) :
    X.ker →+ B ⧸ X.range :=
  (QuotientAddGroup.mk' X.range).comp X.ker.subtype

set_option maxHeartbeats 450000 in
theorem truncated_dual_finite {p : ℕ} [Fact p.Prime] {B : Type*} [AddCommGroup B]
    [Module ℤ_[p] (KummerChar B)] (X : B →+ B) (E : Module.End ℤ_[p] (KummerChar B))
    (hE : ∀ χ, E χ = χ.comp X)
    (hk : Finite (LinearMap.ker ((LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype)))
    (hc : Finite ((KummerChar B ⧸ LinearMap.range E) ⧸
      LinearMap.range ((LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype))) :
    Finite (groupNatural X).ker ∧ Finite ((B ⧸ X.range) ⧸ (groupNatural X).range) := by
  let q := QuotientAddGroup.mk' X.range
  let a : KummerChar (B ⧸ X.range) →+ LinearMap.ker E :=
    (kummerPull q).codRestrict (LinearMap.ker E).toAddSubgroup (by
      intro χ
      change E (χ.comp q) = 0
      rw [hE]
      ext x
      change χ (QuotientAddGroup.mk (X x)) = 0
      rw [show (QuotientAddGroup.mk (X x) : B ⧸ X.range) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩, map_zero])
  have ha : Function.Bijective a := by
    constructor
    · intro χ ψ h
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · intro χ
      have hz : X.range ≤ χ.val.ker := by
        rintro _ ⟨x,rfl⟩
        have h : χ.val.comp X = 0 := (hE χ.val).symm.trans χ.property
        exact DFunLike.congr_fun h x
      exact ⟨QuotientAddGroup.lift X.range χ.val hz, Subtype.ext (AddMonoidHom.ext fun _ => rfl)⟩
  have hr : (selmerDual (AddCircle (1 : ℚ)) X).range = (LinearMap.range E).toAddSubgroup := by
    ext χ
    constructor
    · rintro ⟨ψ,rfl⟩
      exact ⟨ψ,hE ψ⟩
    · rintro ⟨ψ,rfl⟩
      exact ⟨ψ,(hE ψ).symm⟩
  let b := (selmerCoinvariants (AddCircle (1 : ℚ)) X).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hr)
  let g := (LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype
  let f := selmerDual (AddCircle (1 : ℚ)) (groupNatural X)
  have comm (χ : KummerChar (B ⧸ X.range)) : b (f χ) = g (a χ) := by
    have eq : f χ = selmerCoinvariants (AddCircle (1 : ℚ)) X
        (QuotientAddGroup.mk (χ.comp q)) := by
      apply AddMonoidHom.ext
      intro x
      rfl
    rw [eq]
    change QuotientAddGroup.quotientAddEquivOfEq hr
      ((selmerCoinvariants (AddCircle (1 : ℚ)) X).symm
        (selmerCoinvariants (AddCircle (1 : ℚ)) X _)) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  have hs := defectLinearSquare (R := ℤ_[p]) (C := ↥(LinearMap.ker E))
    (D := KummerChar B ⧸ LinearMap.range E) f g (fun x => a x) (fun x => b x)
    ha b.bijective (map_zero a) (map_zero b) (map_add a) (map_add b) comm hk hc
  exact dual_finite_defect (groupNatural X) hs.1 hs.2

end Q484.Signed
