import Q484.Spectral.SystemIncidence
import Q484.Spectral.WireStep

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {S : Type} (D : S → Type) (o : S)

private abbrev starBasis (j : S) :=
  incidenceBasis (fun b : Bool => if b then j else o) (fun _ => D j)

private def starMap (V : (∀ s, D s) → ℂ) (i : S) :
    Matrix (D i) (∀ j, starBasis D o j i) ℂ :=
  fun x y => if y i ⟨true, rfl⟩ = x then
    if h : i = o then V (fun j => y j ⟨false, h.symm⟩) else 1
    else 0

private def starWire (j : S) : (∀ i, starBasis D o j i) → ℂ :=
  incidenceTensor (fun b : Bool => if b then j else o) (fun _ => D j)
    (fun y => wireEnd (y false) (y true))

variable [Fintype S] [∀ s, Fintype (D s)]

private theorem contractStar (V : (∀ s, D s) → ℂ) :
    contractSites (starMap D o V) (siteProduct (d := starBasis D o) (starWire D o)) = V := by
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single (fun _ j _ => x j)]
  · have hm (i : S) : starMap D o V i (x i) (fun j _ => x j) =
        if i = o then V x else 1 := by
      by_cases h : i = o <;> simp [starMap, h]
    simp [hm, siteProduct, starWire, incidenceTensor, incidenceEquiv, wireEnd]
  · intro y _ hy
    by_cases h : ∀ i, y i i ⟨true, rfl⟩ = x i
    · by_cases k : ∀ j, y o j ⟨false, rfl⟩ = y j j ⟨true, rfl⟩
      · exfalso
        apply hy
        funext i j b
        rcases b with ⟨b, hb⟩
        cases b
        · change o = i at hb
          subst i
          exact (k j).trans (h j)
        · change j = i at hb
          subst i
          exact h j
      · obtain ⟨j, hj⟩ := not_forall.mp k
        refine mul_eq_zero.mpr (.inr ?_)
        unfold siteProduct
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        change wireEnd (y o j ⟨false, rfl⟩) (y j j ⟨true, rfl⟩) = 0
        exact ite_eq_right hj
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [starMap, hi]), zero_mul]
  · simp

private theorem starValue (G : OrdinarySystem S) (E : S → Type)
    {f g : ∀ i, Fintype (E i)} (V : (∀ s, E s) → ℂ) :
    @OrdinarySystem.value S _ G E f V = @OrdinarySystem.value S _ G E g V := by
  rw [Subsingleton.elim f g]

theorem OrdinarySystem.starRestriction (G : OrdinarySystem S) (D : S → Type)
    [∀ i, Fintype (D i)] (o : S) (V : (∀ s, D s) → ℂ) :
    G.value D V ≤ ∏ s, G.placed (fun b : Bool => if b then s else o)
      (fun _ => D s) (fun y => wireEnd (y false) (y true)) := by
  have h := G.mono D _ (starMap D o V) (siteProduct (d := starBasis D o) (starWire D o))
  rw [contractStar, G.mult S (starBasis D o) (starWire D o)] at h
  refine h.trans_eq (Finset.prod_congr rfl ?_)
  intro j _
  unfold OrdinarySystem.placed
  exact starValue G (starBasis D o j) (starWire D o j)

end
end Q484.Spectral
