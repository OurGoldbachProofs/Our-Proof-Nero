import Q484.Height.PureCopies
import Q484.Upper.Dual

namespace Q484.Height
open Q484.Crystal Q484.Upper
noncomputable section

variable {I Γ : Type} [LinearOrder I] [Group Γ] {N : ℕ}

/-- The divided marked coordinates carry minus signs, while the scalar
and both pure matrices retain their original coordinates. -/
def columnSplit (I : Type) [LinearOrder I] (N : ℕ) :
    (Col I (PairIndex I) → ZMod N) ≃ₗ[ZMod N]
      MOneCoords I (ZMod N) × PureCopies (ZMod N) where
  toFun x := ((x .scalar, fun i => (-x (.log i 0), -x (.log i 1)),
    fun p => -x (.center p)), (splitPureCopies I (ZMod N) x).2)
  invFun y := (splitPureCopies I (ZMod N)).symm
    ((y.1.1, fun i => (-(y.1.2.1 i).1, -(y.1.2.1 i).2), fun p => -y.1.2.2 p), y.2)
  left_inv x := by
    funext a
    cases a with
    | log i t => fin_cases t <;> simp [splitPureCopies]
    | center p => simp [splitPureCopies]
    | _ => rfl
  right_inv y := by
    rcases y with ⟨⟨s,v,z⟩,D⟩
    exact Prod.ext (Prod.ext rfl (Prod.ext
      (funext fun i => Prod.ext (neg_neg (v i).1) (neg_neg (v i).2))
      (funext fun p => neg_neg (z p)))) rfl
  map_add' x y := by
    have h (a b : ZMod N) : -(a + b) = -a + -b := by abel
    exact Prod.ext (Prod.ext rfl (Prod.ext
      (funext fun i => Prod.ext (h (x (.log i 0)) (y (.log i 0)))
        (h (x (.log i 1)) (y (.log i 1))))
      (funext fun p => h (x (.center p)) (y (.center p))))) rfl
  map_smul' a x := by
    have h (b : ZMod N) : -(a • b) = a • (-b) := (smul_neg a b).symm
    exact Prod.ext (Prod.ext rfl (Prod.ext
      (funext fun i => Prod.ext (h (x (.log i 0))) (h (x (.log i 1))))
      (funext fun p => h (x (.center p))))) rfl

variable (ρ : Γ →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
  (τ : Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))

def columnProduct : Γ →* CoordinateAut (Col I (PairIndex I)) N where
  toFun g := (columnSplit I N).trans (((ρ g).prodCongr (τ g)).trans (columnSplit I N).symm)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    rw [map_one, map_one]
    exact (columnSplit I N).symm_apply_apply x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    rw [map_mul, map_mul]
    let f := columnSplit I N
    change f.symm (ρ g (ρ h (f x).1), τ g (τ h (f x).2)) =
      f.symm (ρ g (f (f.symm (ρ h (f x).1, τ h (f x).2))).1,
        τ g (f (f.symm (ρ h (f x).1, τ h (f x).2))).2)
    rw [f.apply_symm_apply]

theorem columnProduct_split (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    columnSplit I N (columnProduct ρ τ g x) =
      (ρ g (columnSplit I N x).1, τ g (columnSplit I N x).2) :=
  (columnSplit I N).apply_symm_apply _

theorem columnProduct_fst (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    (columnSplit I N (columnProduct ρ τ g x)).1 = ρ g (columnSplit I N x).1 :=
  congrArg Prod.fst (columnProduct_split ρ τ g x)

theorem columnProduct_snd (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    (splitPureCopies I (ZMod N) (columnProduct ρ τ g x)).2 =
      τ g (splitPureCopies I (ZMod N) x).2 :=
  congrArg Prod.snd (columnProduct_split ρ τ g x)

end
end Q484.Height

