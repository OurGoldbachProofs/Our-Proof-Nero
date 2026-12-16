import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
open scoped Classical

variable {S J : Type*} {d : S → Type*}

noncomputable def diagonalProductMap (J : Type*) (d : S → Type*) (i : S) :
    Matrix (d i) (J → d i) ℂ :=
  fun x y => if y = (fun _ => x) then 1 else 0

/-- Identify all incoming labels at each site, including the empty product. -/
theorem contract_diagonalProduct [Fintype S] [Fintype J] [∀ i, Fintype (d i)]
    (T : J → ((i : S) → d i) → ℂ) :
    contractSites (diagonalProductMap J d) (siteProduct (d := fun _ => d) T) =
      fun x => ∏ j, T j x := by
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single (fun i (_ : J) => x i)]
  · simp [diagonalProductMap, siteProduct]
  · intro y _ hy
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hy)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagonalProductMap, hi]), zero_mul]
  · simp

end Q484.Spectral
