import Q484.Curve.TwoTorsion
import Q484.Curve.TraceBridge
import Q484.Curve.TraceRank

namespace Q484.Curve
open Module WeierstrassCurve.Affine

noncomputable section

private theorem finiteModTwo {A : Type*} [AddCommGroup A] {n : ℕ}
    (h : finrank (ZMod 2) (ModTwo A) = n + 2) :
    FiniteDimensional (ZMod 2) (ModTwo A) := by
  by_contra hn
  have hz := Module.finrank_of_not_finite hn
  omega

theorem integerLatticeDimension {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {d : ℕ} (i : (Fin d → ℤ) →+ (descentCurve F).Point)
    (hi : Function.Injective i) (hf : i.range.index ≠ 0) :
    finrank (ZMod 2) (ModTwo (descentCurve F).Point) = d + 2 := by
  apply latticeTwoDimension (Int.castRingHom (ZMod 2)) _ i hi hf (descentTwoTorsion F)
  intro x
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 2)

variable {K F : Type*} [Field K] [CharZero K] [DecidableEq K]
  [Field F] [CharZero F] [DecidableEq F]
  [DecidableEq ℚ_[2]]

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve K)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

/-- The two global ranks are the ranks of finite-index free lattices.
Locally the lattices are the images of inverse logarithms. -/
theorem ellipticRankDifference
    {D S U : Type*} [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    [AddCommGroup S] [Module (ZMod 2) S] [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (loc : G →+ L) (base : B →+ C) (comm : ∀ x, lt (loc x) = base (tr x))
    (res : ∀ x, loc (incl x) = li (base x))
    {r s : ℕ}
    (g : (Fin r → ℤ) →+ G) (ig : Function.Injective g) (fg : g.range.index ≠ 0)
    (b₀ : (Fin s → ℤ) →+ B) (ib : Function.Injective b₀) (fb : b₀.range.index ≠ 0)
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l) (fl : l.range.index ≠ 0)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c) (fc : c.range.index ≠ 0)
    (σ : L →+ L) (inv : ∀ x, lt (σ x) = lt x)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))
    (pts : D →ₗ[ZMod 2] ModTwo G) (hd : finrank (ZMod 2) D = 2)
    (vanish : ∀ x, onModTwo lt (onModTwo loc (pts x)) = 0)
    (norm : S →ₗ[ZMod 2] U) (total : finrank (ZMod 2) S ≤ 4)
    (hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm))
    (a b : LinearMap.ker (onModTwo tr) →ₗ[ZMod 2] LinearMap.ker norm)
    (pair : Function.Injective (a.prod b))
    (j : LinearMap.ker norm →ₗ[ZMod 2] U) (u v : ModTwo L →ₗ[ZMod 2] U)
    (hu : ∀ x : LinearMap.ker (onModTwo tr), u (onModTwo loc x.val) = j (a x))
    (hv : ∀ x : LinearMap.ker (onModTwo tr), v (onModTwo loc x.val) = j (b x))
    (ind : Function.Injective (u.comp ((onModTwo loc).comp pts)))
    (act : U →ₗ[ZMod 2] U) (eqv : ∀ y, u (onModTwo σ y) = act (u y)) :
    r = s + 2 := by
  have hg := integerLatticeDimension g ig fg
  have hb := integerLatticeDimension b₀ ib fb
  have hl := localTwoDimension l il fl (descentTwoTorsion F)
  have hc := localTwoDimension c ic fc (descentTwoTorsion ℚ_[2])
  have fg₂ := finiteModTwo hg
  have fb₂ := finiteModTwo hb
  have fl₂ := finiteModTwo hl
  have fc₂ := finiteModTwo hc
  exact globalRankDifference tr incl deg lt li ldeg loc base comm res hg hb hl hc
    σ inv sum pts hd vanish norm total hr a b pair j u v hu hv ind act eqv

end
end Q484.Curve

