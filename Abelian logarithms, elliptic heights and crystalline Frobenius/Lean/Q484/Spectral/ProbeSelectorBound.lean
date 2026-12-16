import Q484.Spectral.FullDiagonal

namespace Q484.Spectral
open Real
open scoped Classical

theorem probeSelector_ne_zero (S : Type) :
    fullDiagonal (Set.univ : Set S) (ZMod 2) ≠ 0 :=
  fullDiagonal_ne_zero _ _

theorem probeSelectorBound {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (F : Γ → WholePlane Δ) (diag : ∀ γ, (F γ).diagonals)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (p : S → ℝ × ℝ) (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) (γ : Γ) :
    Δ (Set.range p) * (log (((F γ).atSites S p hp ap).value
      (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))) / log 2) = Δ (Set.range p) := by
  have aux (I : Set S) [dec : ∀ i, Decidable (i ∈ I)] (hi : I.Nonempty) :
      Δ (Set.range p) * (log (((F γ).atSites S p hp ap).value
        (fun i => i ∈ I → ZMod 2) (fullDiagonal I (ZMod 2))) / log 2) = Δ (p '' I) := by
    have h := diag γ S p hp ap I hi (ZMod 2)
    rw [ZMod.card, Nat.cast_ofNat,
      div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one] at h
    have he : dec = fun i => Classical.propDecidable (i ∈ I) := Subsingleton.elim _ _
    subst dec
    exact h
  simpa only [Set.image_univ] using aux Set.univ Set.univ_nonempty

end Q484.Spectral
