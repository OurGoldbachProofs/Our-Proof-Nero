import Q484.Readout.CollectWords
import Q484.Arch.Polydisc

namespace Q484.Readout

variable {n d : ℕ}

noncomputable def wordCoefficient {F : Type*} [AddCommMonoid F]
    (a : (Fin n → Fin d) → F) (k : Fin d → ℕ) : F :=
  ∑ u : Fin n → Fin d, if wordIndex ⟨n, u⟩ = k then a u else 0

theorem wordCoefficient_sum (a : (Fin n → Fin d) → ℂ)
    (s : Finset (Fin d → ℕ)) (hs : ∀ u : Fin n → Fin d, wordIndex ⟨n,u⟩ ∈ s)
    (z : Fin d → ℂ) :
    ∑ k ∈ s, wordCoefficient a k * ∏ i, z i ^ k i =
      ∑ u, a u * ∏ j, z (u j) := by
  simp only [wordCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.sum_eq_single_of_mem (wordIndex ⟨n,u⟩) (hs u)]
  · rw [if_pos rfl, wordIndex_prod]
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]

theorem wordCoefficient_unique (a b : (Fin n → Fin d) → ℂ)
    (h : ∀ z : Fin d → ℂ, ∑ u, a u * ∏ j, z (u j) = ∑ u, b u * ∏ j, z (u j))
    (k : Fin d → ℕ) : wordCoefficient a k = wordCoefficient b k := by
  let s := insert k (Finset.univ.image (fun u : Fin n → Fin d => wordIndex ⟨n,u⟩))
  have hs (u : Fin n → Fin d) : wordIndex ⟨n,u⟩ ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply Q484.Arch.polycircle_sum_coeff_le s
    (fun l => wordCoefficient a l - wordCoefficient b l) k (Finset.mem_insert_self _ _)
  intro z _
  simp only [sub_mul, Finset.sum_sub_distrib, wordCoefficient_sum a s hs z,
    wordCoefficient_sum b s hs z, h z, sub_self, norm_zero, le_refl]

end Q484.Readout
