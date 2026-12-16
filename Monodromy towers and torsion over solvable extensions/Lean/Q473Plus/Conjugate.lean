import Q473Plus.DivisionLayers

open Matrix
namespace Q473Plus
open Exact
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]
local notation "GLp" => Matrix.GeneralLinearGroup N ℤ_[p]

def changeBasis (a : GLp) (n : ℕ) : (N → ZMod (p^n)) ≃+ (N → ZMod (p^n)) where
  toFun := (a.val.map (PadicInt.toZModPow n)).mulVec
  invFun := (a.inv.map (PadicInt.toZModPow n)).mulVec
  left_inv x := by
    rw [mulVec_mulVec, ← Matrix.map_mul, a.inv_val, Matrix.map_one, one_mulVec] <;> simp
  right_inv x := by
    rw [mulVec_mulVec, ← Matrix.map_mul, a.val_inv, Matrix.map_one, one_mulVec] <;> simp
  map_add' := Matrix.mulVec_add _

theorem intertwine (a b c : GLp) (h : a*b = c*a) (n : ℕ) (x : N → ZMod (p^n)) :
    changeBasis a n ((b.val.map (PadicInt.toZModPow n)).mulVec x) =
    (c.val.map (PadicInt.toZModPow n)).mulVec (changeBasis a n x) := by
  change (a.val.map _).mulVec _ = _ *ᵥ ((a.val.map _).mulVec x)
  have eq : a.val * b.val = c.val * a.val := congrArg Units.val h
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, eq]

def conjugateFiltration {H J : Subgroup GLp} (a : GLp)
    (e : H ≃* J) (he : ∀ b : H, a * b.val = (e b).val * a) (n : ℕ) :
    FilteredEquiv (matrixFixed H n) (matrixFixed J n) where
  equiv := changeBasis a n
  layer h x := by
    constructor
    · intro hx b hb
      apply (changeBasis a n).injective
      rw [intertwine a b.val (e b).val (he b)]
      exact hx (e b) (Subgroup.map_derivedSeries_le_derivedSeries e.toMonoidHom h
        ⟨b,hb,rfl⟩)
    · intro hx c hc
      obtain ⟨b,hb,rfl⟩ :=
        Subgroup.derivedSeries_le_map_derivedSeries (show Function.Surjective e.toMonoidHom from e.surjective) h hc
      exact (intertwine a b.val (e b).val (he b) n x).symm.trans
        (congrArg (changeBasis a n) (hx b hb))

end
end Q473Plus

