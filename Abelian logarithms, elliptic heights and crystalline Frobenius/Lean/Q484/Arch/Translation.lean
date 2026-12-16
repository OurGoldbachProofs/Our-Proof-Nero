import Q484.Arch.Uniform

namespace Q484.Arch

variable {α : Type*} [Fintype α] {d N L R : ℕ}

theorem interior_shift (ν : α → Fin d → ℕ) (hl : 0 < L) (hr : 0 < R)
    (hn : L * R ^ 40 ≤ N) (x : α × (Fin d → Fin N))
    (hx : x ∉ boxBad α d (axisBad N L R)) (u : Fin d → ℤ)
    (hu : u ∈ retainedModes d L) :
    ∃ y : α × (Fin d → Fin N), frequency ν y = frequency ν x + u := by
  have hi (i : Fin d) :
      ∃ j : Fin N, (j.val : ℤ) = ((x.2 i).val : ℤ) + u i := by
    have ha : x.2 i ∉ axisBad N L R :=
      fun h => hx ((mem_boxBad α d x).mpr ⟨i, h⟩)
    obtain ⟨h₁, h₂, _⟩ := (axis_partition hl hr hn).2.2 _ ha
    have hb := abs_le.mp (retainedModes_mem.mp hu i)
    exact ⟨⟨(((x.2 i).val : ℤ) + u i).toNat, by omega⟩, by simp; omega⟩
  choose j hj using hi
  refine ⟨(x.1, j), ?_⟩
  funext i
  simp only [frequency, Pi.add_apply, hj]
  ring

open Matrix

/-- Character translation in a commutative algebra such as the product
of the truncated jet rings. The representation of the multiplier F
and the character columns V is in the original coefficient basis. -/
theorem character_translation {I G A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra ℂ A]
    (label : I → G) (hinj : Function.Injective label)
    (χ : G → A) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (coord : A →ₗ[ℂ] (I → ℂ)) (s : Finset G) (c : G → ℂ)
    (U V F : Matrix I I ℂ) (hinv : U * V = 1)
    (hv : ∀ x, (fun y => V y x) = coord (χ (label x)))
    (hf : ∀ a, F *ᵥ coord a = coord ((∑ u ∈ s, c u • χ u) * a))
    (x : I) (hx : ∀ u ∈ s, ∃ j, label j = label x + u) (y : I) :
    (U * F * V) y x = (∑ u ∈ s, c u • modeMatrix label u) y x := by
  change ((U * F) *ᵥ (fun j => V j x)) y = _
  rw [← Matrix.mulVec_mulVec, hv, hf, Finset.sum_mul]
  have hc (u : G) (hu : u ∈ s) :
      (U *ᵥ coord ((c u • χ u) * χ (label x))) y =
        (c u • modeMatrix label u) y x := by
    obtain ⟨j, hj⟩ := hx u hu
    rw [smul_mul_assoc, ← hχ, add_comm, ← hj, map_smul, ← hv, Matrix.mulVec_smul]
    have he : (U *ᵥ (fun k => V k j)) y = (1 : Matrix I I ℂ) y j := by
      rw [← hinv]
      rfl
    simp only [Pi.smul_apply, he, Matrix.one_apply, Matrix.smul_apply, modeMatrix,
      Matrix.of_apply, ← hj, hinj.eq_iff]
  rw [map_sum, Matrix.mulVec_sum, Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl hc

end Q484.Arch
