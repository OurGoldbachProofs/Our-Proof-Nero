import Q484.Readout.GridComplete

namespace Q484.Readout
noncomputable section

variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def fullGridPerm : G →* Equiv.Perm (FullGrid I N) where
  toFun g := {
    toFun := fun p => (p.1, gridPerm label hinj honto Q hQ p.1.val g p.2)
    invFun := fun p => (p.1, (gridPerm label hinj honto Q hQ p.1.val g).symm p.2)
    left_inv := by intro p; exact Prod.ext rfl (Equiv.symm_apply_apply _ _)
    right_inv := by intro p; exact Prod.ext rfl (Equiv.apply_symm_apply _ _) }
  map_one' := by
    apply Equiv.ext
    intro p
    change (p.1, gridPerm label hinj honto Q hQ p.1.val 1 p.2) = p
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro p
    change (p.1, gridPerm label hinj honto Q hQ p.1.val (g*h) p.2) = _
    rw [map_mul]
    rfl

theorem fullGridPerm_apply (g : G) (p : FullGrid I N) :
    fullGridPerm label hinj honto Q hQ g p =
      (p.1, gridPerm label hinj honto Q hQ p.1.val g p.2) := rfl

theorem globalLetter_fullGridPerm (g : G) (p : FullGrid I N) :
    globalLetter label hinj honto Q hQ g (globalRow p.1.val p.2.1 p.2.2) =
      globalRow (fullGridPerm label hinj honto Q hQ g p).1.val
        (fullGridPerm label hinj honto Q hQ g p).2.1
        (fullGridPerm label hinj honto Q hQ g p).2.2 :=
  globalLetter_gridPerm label hinj honto Q hQ p.1.val g p.2

def orderedGridPerm (k : ℕ) : G →* Equiv.Perm (Fin k → FullGrid I N) where
  toFun g := {
    toFun := fun p j => fullGridPerm label hinj honto Q hQ g (p j)
    invFun := fun p j => (fullGridPerm label hinj honto Q hQ g).symm (p j)
    left_inv := by intro p; funext j; exact Equiv.symm_apply_apply _ _
    right_inv := by intro p; funext j; exact Equiv.apply_symm_apply _ _ }
  map_one' := by
    apply Equiv.ext
    intro p
    funext j
    change fullGridPerm label hinj honto Q hQ 1 (p j) = p j
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro p
    funext j
    change fullGridPerm label hinj honto Q hQ (g*h) (p j) = _
    rw [map_mul]
    rfl

theorem orderedGridPerm_apply (k : ℕ) (g : G) (p : Fin k → FullGrid I N) (j : Fin k) :
    orderedGridPerm label hinj honto Q hQ k g p j =
      fullGridPerm label hinj honto Q hQ g (p j) := rfl

end
end Q484.Readout
