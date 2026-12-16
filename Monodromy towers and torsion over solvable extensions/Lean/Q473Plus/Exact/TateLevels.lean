import Q473.PrimeBridge.FromLevels
import Q473Plus.Filtered

noncomputable section
namespace Q473Plus.Exact
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]
    [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]

def pointFixed (X : Type*) [AddCommGroup X] [DistribMulAction Γ X] (p n h : ℕ) :
    AddSubgroup (killedBy X p n) where
  carrier := {x | ∀ g ∈ Subgroup.derivedSeries Γ h, g • (x : X) = (x : X)}
  zero_mem' g _ := smul_zero g
  add_mem' := by
    intro x y hx hy g hg
    change g • (x.val+y.val) = x.val+y.val
    rw [smul_add,hx g hg,hy g hg]
  neg_mem' := by
    intro x hx g hg
    change g • (-x.val) = -x.val
    rw [smul_neg,hx g hg]

def matrixFixed (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (n h : ℕ) :
    AddSubgroup (N → ZMod (p^n)) where
  carrier := {v | ∀ z ∈ Subgroup.derivedSeries H h,
    (z.val.val.map (PadicInt.toZModPow n)).mulVec v = v}
  zero_mem' _ _ := Matrix.mulVec_zero _
  add_mem' := by
    intro x y hx hy z hz
    rw [Matrix.mulVec_add,hx z hz,hy z hz]
  neg_mem' := by
    intro x hx z hz
    rw [Matrix.mulVec_neg,hx z hz]

def finiteLayerEquiv (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n) :
    FilteredEquiv (pointFixed Γ X p n)
      (matrixFixed (LayerCoordinates.representation Γ E).range n) where
  equiv := E.coord n hn
  layer := by
    intro h x
    let ρ := LayerCoordinates.representation Γ E
    constructor
    · intro fixed g hg
      have hv := fixed (ρ.rangeRestrict g)
        (Subgroup.map_derivedSeries_le_derivedSeries ρ.rangeRestrict h ⟨g,hg,rfl⟩)
      let y : killedBy X p n := ⟨g • x.val,by
        change (p^n) • (g • x.val) = 0
        rw [smul_comm,show (p^n) • x.val = 0 from x.property,smul_zero]⟩
      have e := LayerCoordinates.representation_apply Γ E n hn g x y rfl
      exact congrArg (fun z : killedBy X p n => z.val)
        ((E.coord n hn).injective (e.symm.trans hv))
    · intro fixed z hz
      obtain ⟨g,hg,rfl⟩ :=
        Subgroup.derivedSeries_le_map_derivedSeries ρ.rangeRestrict_surjective h hz
      exact LayerCoordinates.representation_apply Γ E n hn g x x (fixed g hg)

end Q473Plus.Exact
