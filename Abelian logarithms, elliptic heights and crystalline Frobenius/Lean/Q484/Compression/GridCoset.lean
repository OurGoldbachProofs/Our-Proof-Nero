import Q484.Compression.DirectionLabel
import Q484.Compression.Coset

namespace Q484.Compression
variable {S γ ι : Type*} [AddCommGroup S] [Fintype γ]
    [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]

theorem grid_coset_character (v : γ → ι → ℤ) (χ : γ → AddChar S ℂ)
    (e : H → S) (he : ∀ g t, χ g (e t) = gridLabel H (v g) t)
    (x : γ → ℤ) (a : S) (t : H) :
    (∏ g, χ g (a + e t) ^ x g) =
      (∏ g, χ g a ^ x g) * gridLabel H (directionDelta v x) t := by
  rw [gridLabel_directionDelta, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [AddChar.map_add_eq_mul, he, mul_zpow]

theorem grid_coset_split (T : AddSubgroup S) (v : γ → ι → ℤ) (χ : γ → AddChar S ℂ)
    (e : H ≃ T) (he : ∀ g t, χ g (e t).val = gridLabel H (v g) t)
    (x : γ → ℤ) (a : S ⧸ T) (t : H) :
    (∏ g, χ g ((cosetSplit T).symm (a,e t)) ^ x g) =
      (∏ g, χ g (cosetRep T a) ^ x g) * gridLabel H (directionDelta v x) t :=
  grid_coset_character H v χ (fun t => (e t).val) he x (cosetRep T a) t

end Q484.Compression
