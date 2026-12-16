import Q484.Smooth.MixedDigit

namespace Q484.Smooth

variable (W : Type*) [DecidableEq W] {V X : Type*} (G : V → Matrix X X ℂ)

noncomputable def spectatorAction (q : W → V) : Matrix (X × W) (X × W) ℂ :=
  Matrix.blockDiagonal fun w => G (q w)

theorem spectatorAction_zero [Zero V] [DecidableEq X] (hg : G 0 = 1) :
    spectatorAction W G 0 = 1 := by
  simp only [spectatorAction, Pi.zero_apply, hg]
  exact Matrix.blockDiagonal_one

theorem spectatorAction_add [Add V] [Fintype X] [Fintype W]
    (ha : ∀ a b, G (a + b) = G a * G b) (p q : W → V) :
    spectatorAction W G (p + q) = spectatorAction W G p * spectatorAction W G q := by
  simp only [spectatorAction, Pi.add_apply, ha]
  exact Matrix.blockDiagonal_mul _ _

theorem spectatorDigit [AddCommGroup V] [Module ℂ V] (q : V) (N k : ℕ) (u : ℤ) :
    digitAction N k (fun _ : W => q) (spectatorAction W G) u =
      Matrix.blockDiagonal (fun _ : Fin k → Fin N =>
        Matrix.blockDiagonal (fun _ : W => G ((u : ℂ) • q))) := by
  rfl

end Q484.Smooth
