import Q473Plus.Layers
import Q473Plus.Split

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
noncomputable section

def FilteredFiniteness (g d : ℕ) : Prop :=
  ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
    Nonempty (FilteredEquiv (layers i.variety) (layers j.variety))

theorem filteredFiniteness_of_local {g d : ℕ} (primes : PrimeClaim g d)
    (localFinite : ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∃ f : Member g d → Fin c,
      ∀ i j, f i = f j → Nonempty (FilteredEquiv
        (primaryLayers id (layers i.variety) p)
        (primaryLayers id (layers j.variety) p))) :
    FilteredFiniteness g d := by
  classical
  obtain ⟨S, hp, hs⟩ := primes
  choose c f matchLocal using fun p : ↥S => localFinite p (hp p p.property)
  let val : ↥S → ℕ := Subtype.val
  refine finiteFilteredRepresentatives (fun i : Member g d => layers i.variety)
    (fun i => primaryLayers val (layers i.variety)) ?_
    (D := fun p => Fin (c p)) (fun i p => f p i) (fun i j p => matchLocal p i j)
  intro i
  refine ⟨decompose val (fun p => hp p p.property) Subtype.val_injective ?_ ?_
    (layers i.variety)⟩
  · intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  · rintro p hprime ⟨y, hy, hne⟩
    have hmem : p ∈ S := by
      by_contra hnot
      exact hne (Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p hprime
        hnot y.val y.property (congrArg Subtype.val hy)))
    exact ⟨⟨p,hmem⟩,rfl⟩

end
end Q473Plus
