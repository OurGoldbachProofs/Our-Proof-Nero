import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalBlocks
import Q484.Local.WaveShear

namespace Q484.Upper
open Q484.Smooth Q484.Local

variable (Λ A R : Type) {G K : Type} {d J₀ : ℕ}
    (π : Equiv.Perm (JetIndex d J₀ × G))

/-- Keep the label and retained coefficient fixed. Each register is read
in the order (jet, group), even though the two arrays are stored separately. -/
def polyRegister :
    Equiv.Perm (Λ × ((A × (R → G)) × (R → JetIndex d J₀))) where
  toFun x := (x.1, (x.2.1.1, fun r => (π (x.2.2 r, x.2.1.2 r)).2),
    fun r => (π (x.2.2 r, x.2.1.2 r)).1)
  invFun x := (x.1, (x.2.1.1, fun r => (π.symm (x.2.2 r, x.2.1.2 r)).2),
    fun r => (π.symm (x.2.2 r, x.2.1.2 r)).1)
  left_inv := by
    rintro ⟨l,⟨a,g⟩,j⟩
    simp
  right_inv := by
    rintro ⟨l,⟨a,g⟩,j⟩
    simp

theorem polyRegister_key (i : Λ × ((A × (R → G)) × (R → JetIndex d J₀))) :
    ((polyRegister Λ A R π i).1, (polyRegister Λ A R π i).2.1.1) =
      (i.1, i.2.1.1) := rfl

theorem polyRegister_key_iff (i j : Λ × ((A × (R → G)) × (R → JetIndex d J₀))) :
    ((polyRegister Λ A R π i).1, (polyRegister Λ A R π i).2.1.1) =
      ((polyRegister Λ A R π j).1, (polyRegister Λ A R π j).2.1.1) ↔
      (i.1, i.2.1.1) = (j.1, j.2.1.1) := Iff.rfl

theorem polyRegister_row (i : Λ × ((A × (R → G)) × (R → JetIndex d J₀))) (r : R) :
    ((polyRegister Λ A R π i).2.2 r, (polyRegister Λ A R π i).2.1.2 r) =
      π (i.2.2 r, i.2.1.2 r) := rfl

theorem polyRegister_waveShear [DecidableEq Λ] [DecidableEq A] [Fintype R] [Field K]
    (U : R → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K) :
    waveShear (polyRegister Λ A R π)
      (globalBlocks (fun _ : Λ => globalShiftJointField A U)) =
    globalBlocks (fun _ : Λ => globalShiftJointField A (fun r => waveShear π (U r))) := by
  rfl

end Q484.Upper
