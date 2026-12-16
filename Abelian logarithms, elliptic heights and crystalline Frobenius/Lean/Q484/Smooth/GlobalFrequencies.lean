import Q484.Smooth.GlobalLabelEquiv

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
variable {α β G : Type} {N d : ℕ} [NeZero N] (κ : (ZMod N)ˣ)
    (g D : Matrix (Fin d) (Fin d) (ZMod N)) (q : α × β → G → Fin d → ZMod N)

def globalFrequencies (r : α × β) (a : G) :=
  ((κ : ZMod N) • q r a) ᵥ* D

theorem globalFrequencies_mul (hD : D * g = 1) (r : α × β) (a : G) (j : Fin d) :
    ∑ i, globalFrequencies κ D q r a i * g i j = (κ : ZMod N) * q r a j := by
  change (globalFrequencies κ D q r a ᵥ* g) j = _
  rw [globalFrequencies, vecMul_vecMul, hD, vecMul_one]
  rfl

theorem globalFrequencies_injective (hD : D * g = 1) (r : α × β) (h : Function.Injective (q r)) :
    Function.Injective (globalFrequencies κ D q r) := by
  intro a b he
  apply h
  funext j
  apply κ.isUnit.mul_left_cancel
  rw [← globalFrequencies_mul κ g D q hD r a j, ← globalFrequencies_mul κ g D q hD r b j, he]

theorem globalFrequencies_bijective [Fintype G] (hD : D * g = 1)
    (r : α × β) (h : Function.Bijective (q r)) :
    Function.Bijective (globalFrequencies κ D q r) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨globalFrequencies_injective κ g D q hD r h.1,
      Fintype.card_congr (Equiv.ofBijective (q r) h)⟩

end
end Q484.Smooth
