import Q473Plus.Volume.FrameLift
import Q473Plus.Volume.GlobalDenominator

namespace Q473Plus.Volume.Cartier

variable {I O : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)

theorem standard_denominator
    (inter : ∀ i j, ∃ o, left o = i ∧ right o = j)
    (injective : ∀ o, Function.Injective (F o))
    (z : I → frameSections left right F G a) (hz : ∀ i, (z i).val i = 1)
    (generates : ∀ i, Algebra.adjoin ℂ (Set.range
      (fun s : frameSections left right F G a => s.val i)) = ⊤)
    (den : ∀ i, R i) (hne : ∀ i, den i ≠ 0) :
    ∃ n : ℕ, ∃ s : frameSections left right F G (fun o => a o ^ n),
      ∀ i, den i ∣ s.val i ∧ s.val i ≠ 0 := by
  apply common_denominator left right F G a den
  intro i
  obtain ⟨n, s, he, hs⟩ :=
    lift_standard_chart left right F G a i (z i) (hz i) (generates i) (den i)
  refine ⟨n, ⟨s, ?_⟩, he.symm.dvd, ?_⟩
  · intro o
    simpa using hs o
  · intro j
    change s j ≠ 0
    obtain ⟨o, hi, hj⟩ := inter i j
    subst i
    subst j
    intro hj
    apply hne (left o)
    rw [← he]
    apply injective o
    rw [hs, hj, map_zero, mul_zero, map_zero]

end Q473Plus.Volume.Cartier
