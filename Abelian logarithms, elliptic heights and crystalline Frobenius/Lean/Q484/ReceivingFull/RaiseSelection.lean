import Q484.Main.GridSelection
import Q484.HeightGrid.TestCount
import Q484.Scales.Simultaneous

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.ReceivingFull

def receivingCount (n c : ℕ) : ℕ :=
  2*c + 2*(1+(n^2+n+1)+(n^2+n+1))+1

theorem receivingCount_ge (n c : ℕ) : c ≤ receivingCount n c := by
  unfold receivingCount
  omega

private theorem raise_count (n N s c q T : ℕ)
    (hq : 0 < q) (hc : c ≤ s) (hT : T = 0 ∨ N ≤ T)
    (hs : s ^ receivingCount n c ≤ N)
    (ht : 3 * (T * s.choose c) < q^c) :
    3 * (T * s.choose (receivingCount n c)) < q^(receivingCount n c) := by
  rcases hT with he|he
  · rw [he,zero_mul,mul_zero]; exact pow_pos hq _
  have htc : 3*T < q^c := by
    rw [← mul_assoc] at ht
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.choose_pos hc)) ht
  have hs' : s.choose (receivingCount n c) ≤ q^c :=
    (Nat.choose_le_pow _ _).trans (hs.trans (he.trans (by omega)))
  rw [← mul_assoc]
  calc
    _ ≤ 3*T*q^c := Nat.mul_le_mul_left _ hs'
    _ < q^c*q^c := Nat.mul_lt_mul_of_pos_right htc (pow_pos hq _)
    _ = q^(c+c) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hq (by unfold receivingCount; omega)

theorem raise_selection {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    {C : RegularChart E.total base J}
    {Q : fieldRows E.total F} {label : (Fin n → ZMod N) →+ fieldRows E.total F}
    {place : Ideal (𝓞 K)} [place.IsMaximal] {p : ℕ} [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H G : ℝ}
    (hs : s ^ receivingCount n c ≤ N) (hl : receivingCount n c ≤ s)
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) :
    gridSelection (E := E) C Q label place p g s (receivingCount n c) e₀ height Cinc H G := by
  obtain ⟨q,accept,arch,hq,hc,hi,hr,ht,rest⟩ := sel
  refine ⟨q,accept,arch,hq,hl,hi,hr,raise_count n N s c q _ hq hc ?_ hs ht,rest⟩
  have hg : N ≤ Fintype.card (FullGrid (Fin n) N) := by
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    exact Nat.le_self_pow (by omega) _
  by_cases hz : (receivingPlaces F place).card + Fintype.card (InfinitePlace F) = 0
  · left; rw [hz,zero_mul]
  · right; exact hg.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz))

#print axioms raise_selection
end Q484.ReceivingFull
