import Q484.Readout.GlobalRows

namespace Q484.Readout
noncomputable section

abbrev GridBlock (I : Type) (N : ℕ) := (I → ZMod N) × (I → I → ZMod N)

variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q) (x : ℕ)

private def gridMove (g : G) (p : GridBlock I N) : GridBlock I N :=
  (torsionAction label hinj honto g p.1 + x • shiftLabel label honto Q hQ g,
   fun j => torsionAction label hinj honto g (p.2 j))

private theorem gridMove_row (g : G) (p : GridBlock I N) :
    globalLetter label hinj honto Q hQ g (globalRow x p.1 p.2) =
      globalRow x (gridMove label hinj honto Q hQ x g p).1
        (gridMove label hinj honto Q hQ x g p).2 := by
  rw [globalRow, globalLetter, ringAffineAction_apply, Nat.cast_smul_eq_nsmul]
  rfl

private theorem gridRow_inj {p q : GridBlock I N}
    (h : globalRow x p.1 p.2 = globalRow x q.1 q.2) : p = q :=
  congrArg Prod.snd ((ringColumns (I := I) (K := ZMod N)).injective h)

private theorem gridMove_one (p : GridBlock I N) :
    gridMove label hinj honto Q hQ x 1 p = p := by
  apply gridRow_inj x
  rw [← gridMove_row, map_one]
  rfl

private theorem gridMove_mul (g h : G) (p : GridBlock I N) :
    gridMove label hinj honto Q hQ x (g*h) p =
      gridMove label hinj honto Q hQ x g (gridMove label hinj honto Q hQ x h p) := by
  apply gridRow_inj x
  rw [← gridMove_row, ← gridMove_row, ← gridMove_row, map_mul]
  rfl

def gridPerm : G →* Equiv.Perm (GridBlock I N) where
  toFun g := {
    toFun := gridMove label hinj honto Q hQ x g
    invFun := gridMove label hinj honto Q hQ x g⁻¹
    left_inv := by
      intro p
      rw [← gridMove_mul, inv_mul_cancel, gridMove_one]
    right_inv := by
      intro p
      rw [← gridMove_mul, mul_inv_cancel, gridMove_one] }
  map_one' := Equiv.ext (gridMove_one label hinj honto Q hQ x)
  map_mul' g h := Equiv.ext (gridMove_mul label hinj honto Q hQ x g h)

theorem gridPerm_apply (g : G) (p : GridBlock I N) :
    gridPerm label hinj honto Q hQ x g p =
      (torsionAction label hinj honto g p.1 + x • shiftLabel label honto Q hQ g,
       fun j => torsionAction label hinj honto g (p.2 j)) := rfl

theorem globalLetter_gridPerm (g : G) (p : GridBlock I N) :
    globalLetter label hinj honto Q hQ g (globalRow x p.1 p.2) =
      globalRow x (gridPerm label hinj honto Q hQ x g p).1
        (gridPerm label hinj honto Q hQ x g p).2 :=
  gridMove_row label hinj honto Q hQ x g p

end
end Q484.Readout
