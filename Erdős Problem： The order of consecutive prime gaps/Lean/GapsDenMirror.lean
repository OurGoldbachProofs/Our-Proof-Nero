import Mathlib
namespace Gaps.Density
variable {K : ℕ}

def mirror (H : Fin K → ℕ) (i : Fin K) := (Finset.univ.sup H) - H i.rev

theorem mirror_gap (H : Fin K → ℕ) (i j : Fin K) :
    mirror H j - mirror H i = H i.rev - H j.rev := by
  have hi := Finset.le_sup (f := H) (Finset.mem_univ i.rev)
  have hj := Finset.le_sup (f := H) (Finset.mem_univ j.rev)
  unfold mirror
  omega

theorem mirror_mono {H : Fin K → ℕ} (mono : StrictMono H) : StrictMono (mirror H) := by
  intro i j ij
  have lt : j.rev < i.rev := by simpa using ij
  have gap := Nat.sub_pos_of_lt (mono lt)
  rw [← mirror_gap] at gap
  exact Nat.lt_of_sub_pos gap
#print axioms mirror_gap
#print axioms mirror_mono
end Gaps.Density
