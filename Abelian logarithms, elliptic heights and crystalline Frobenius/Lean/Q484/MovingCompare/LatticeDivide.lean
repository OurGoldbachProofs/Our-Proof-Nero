import Q484.MovingCompare.Spaces

namespace Q484.MovingCompare
open Q484.Stopping

theorem lattice_divide {ι : Type} {W : Submodule ℚ (ι → ℚ)} {N : ℕ}
    (hN : 0 < N) (x : lattice W) (hx : reduceIntegral N x.val = 0) :
    ∃ y : lattice W, x = (N : ℤ) • y := by
  have hd (j : ι) : (N : ℤ) ∣ x.val j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val j) N).mp (congrFun hx j)
  choose y hy using hd
  have he : (fun j => (x.val j : ℚ)) = (N : ℚ) • (fun j => (y j : ℚ)) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hy j, Int.cast_mul, Int.cast_natCast]
  have hw : (fun j => (x.val j : ℚ)) ∈ W := x.property
  rw [he] at hw
  have hn : (N : ℚ) ≠ 0 := by positivity
  have hm : y ∈ lattice W := by
    change (fun j => (y j : ℚ)) ∈ W
    simpa only [inv_smul_smul₀ hn] using W.smul_mem (N : ℚ)⁻¹ hw
  refine ⟨⟨y,hm⟩, Subtype.ext ?_⟩
  change x.val = (N : ℤ) • y
  funext j
  simpa only [Pi.smul_apply, smul_eq_mul] using hy j

end Q484.MovingCompare
