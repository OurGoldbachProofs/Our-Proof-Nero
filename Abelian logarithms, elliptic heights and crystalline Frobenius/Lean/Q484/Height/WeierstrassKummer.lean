import Q484.Height.WeierstrassKernel
import Q484.Height.DivisionCocycle
import Q484.Height.KummerIndex

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {I K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L] (N : ℕ) [DecidableEq K]
  (basis : killedBy N (Point (E.baseChange L)) ≃+ (ZMod N × ZMod N))
  (P : I → E.Point) (q : I → Point (E.baseChange L))
  (hq : ∀ i, N • q i = weierstrassBasePoint E L (P i))

/-- Coordinates of the division differences on the torsion kernel. -/
def weierstrassKummer (g : weierstrassKernel E L N) (i : I) : ZMod N × ZMod N :=
  letI := weierstrassKernelAction E L N
  basis (divisionCocycle N _ (q i) (hq i) (weierstrassKernel_base E L N (P i)) g)

theorem weierstrassKummer_diff (g : weierstrassKernel E L N) (i : I) :
    letI := weierstrassKernelAction E L N
    g • q i - q i = (basis.symm (weierstrassKummer E L N basis P q hq g i)).val := by
  let := weierstrassKernelAction E L N
  dsimp only [weierstrassKummer]
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem weierstrassKummer_mul (g h : weierstrassKernel E L N) :
    weierstrassKummer E L N basis P q hq (g * h) =
      weierstrassKummer E L N basis P q hq g + weierstrassKummer E L N basis P q hq h := by
  let := weierstrassKernelAction E L N
  funext i
  simp only [Pi.add_apply, weierstrassKummer, ← map_add]
  apply congrArg basis
  apply Subtype.ext
  rw [divisionCocycle_mul, weierstrassKernel_torsion]
  rfl

/-- Changing the choice of division points adds fixed torsion. -/
theorem weierstrassKummer_independent (q' : I → Point (E.baseChange L))
    (hq' : ∀ i, N • q' i = weierstrassBasePoint E L (P i)) :
    weierstrassKummer E L N basis P q hq = weierstrassKummer E L N basis P q' hq' := by
  let := weierstrassKernelAction E L N
  funext g i
  have ht : q i - q' i ∈ killedBy N (Point (E.baseChange L)) := by
    change N • (q i - q' i) = 0
    rw [smul_sub, hq, hq', sub_self]
  have hf : g • (q i - q' i) = q i - q' i :=
    weierstrassKernel_torsion E L N ⟨_, ht⟩ g
  rw [smul_sub] at hf
  apply basis.symm.injective
  apply Subtype.ext
  rw [← weierstrassKummer_diff, ← weierstrassKummer_diff]
  rw [← sub_add_cancel (g • q i) (g • q' i), hf]
  abel

theorem weierstrassKummer_surjective [Fact N.Prime] {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (π : A →+ (I → ZMod N × ZMod N)) (hπ : Function.Surjective π)
    {b : ℕ} (hpos : 0 < H.index) (hbound : H.index ≤ b) (hl : b < N)
    (realize : ∀ a : H, ∃ g : weierstrassKernel E L N,
      weierstrassKummer E L N basis P q hq g = π a.val) :
    Function.Surjective (weierstrassKummer E L N basis P q hq) :=
  kummer_cocycle_of_bound H π hπ hpos hbound hl _ realize

end
end Q484.Height
