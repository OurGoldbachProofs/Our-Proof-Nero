import Q484.Spectral.Boundary

namespace Q484.Spectral

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/- Appendix B, lines 5165–5171. The origin can include the translation
from the zero-based box. The remainder vector does not depend on the
maximizing site or the direction. -/
def latticePoint (x : Fin r → V) (origin : V) (y : Fin r → ℕ) : V :=
  origin + ∑ j, y j • x j

omit [Module ℝ V] in
theorem latticePoint_checkAt (x : Fin r → V) (origin : V) {R : ℕ}
    (o : Fin r → Fin R) (i : Fin r) :
    latticePoint x origin (checkAt i o) =
      latticePoint x origin (fun j => (o j).val) + x i := by
  unfold latticePoint checkAt
  simp [add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

def fluxRemainder (x : Fin r → V) (origin : V) (R : ℕ)
    (sites : Finset (Fin r)) : V :=
  (∑ y ∈ reachedChecks R sites, latticePoint x origin y) -
    ∑ o : Fin r → Fin R, latticePoint x origin (fun j => (o j).val)

theorem free_projection_sum (x : Fin r → V) (origin : V) (R : ℕ)
    (sites : Finset (Fin r)) (i : Fin r) (hi : i ∈ sites) (g : V →ₗ[ℝ] ℝ) :
    (∑ y ∈ freeChecks R sites i, g (latticePoint x origin y)) =
      g (fluxRemainder x origin R sites) - (R : ℝ) ^ r * g (x i) := by
  have hs : suppliedChecks R i ⊆ reachedChecks R sites :=
    fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
  have hinj : Function.Injective (checkAt i (R := R)) := by
    intro a b h
    funext j
    exact Fin.ext (Nat.add_right_cancel (congrFun h j))
  unfold freeChecks
  rw [Finset.sum_sdiff_eq_sub hs]
  unfold suppliedChecks fluxRemainder
  rw [Finset.sum_image hinj.injOn]
  simp only [latticePoint_checkAt, map_add, map_sub, map_sum,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp [sub_sub]

def inputRemainder (x : Fin r → V) (origin : V) (R : ℕ)
    (sites : Finset (Fin r)) : V :=
  (∑ j ∈ sites, ∑ y ∈ freeChecks R sites j, latticePoint x origin y) -
    fluxRemainder x origin R sites

/- The maximizing port is the output of the check. Removing it from
the sum over all free ports gives the positive support function. -/
theorem free_flux_max (x : Fin r → V) (origin : V) (R : ℕ)
    (sites : Finset (Fin r)) (i : Fin r) (hi : i ∈ sites) (g : V →ₗ[ℝ] ℝ)
    (hmax : ∀ j ∈ sites, g (x j) ≤ g (x i)) (bits : ℝ) :
    (∑ j ∈ sites.erase i, ∑ y ∈ freeChecks R sites j,
        g (latticePoint x origin y) / R * bits) =
      g (inputRemainder x origin R sites) / R * bits +
        (R : ℝ) ^ r / R * bits * sites.sup' ⟨i, hi⟩ (fun j => g (x j)) := by
  have hs : sites.sup' ⟨i, hi⟩ (fun j => g (x j)) = g (x i) :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun j => g (x j)) hi)
  simp only [← Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_erase_eq_sub hi, free_projection_sum x origin R sites i hi g, hs]
  simp only [inputRemainder, map_sub, map_sum]
  ring

end Q484.Spectral
