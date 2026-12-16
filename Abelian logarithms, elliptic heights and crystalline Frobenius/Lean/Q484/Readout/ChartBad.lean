import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry
noncomputable section

private def swapGridColumn {n N : ℕ} (j : Fin n) :
    FullGrid (Fin n) N ≃ FullGrid (Fin n) N :=
  let f : FullGrid (Fin n) N → FullGrid (Fin n) N :=
    fun x => (x.1, x.2.2 j, Function.update x.2.2 j x.2.1)
  have hf : Function.Involutive f := by
    intro x
    simp [f]
  ⟨f, f, hf, hf⟩

private theorem sum_columns {n N : ℕ} [NeZero N] (f : Fin N → (Fin n → ZMod N) → ℕ) :
    (∑ x : FullGrid (Fin n) N, f x.1 x.2.1) =
      (∑ a, ∑ v, f a v) * Fintype.card (Fin n → Fin n → ZMod N) := by
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro v _
  change (∑ _ : Fin n → Fin n → ZMod N, f a v) = _
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

def chartBadComponent (j : Option (Fin n)) : Finset (FullGrid (Fin n) N) :=
  univ.filter fun x => (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∉ C.U

def chartBadSlice (a : Fin N) : Finset (Fin n → ZMod N) :=
  univ.filter fun v => (a.val • Q + label v).toMul.left (⊥ : PrimeSpectrum L) ∉ C.U

theorem chartBad_le :
    (univ.filter fun x => ¬ chartKeep C Q label x).card ≤
      ∑ j, (chartBadComponent C Q label j).card := by
  refine le_trans (b := (univ.biUnion (chartBadComponent C Q label)).card) (card_le_card ?_) card_biUnion_le
  intro x hx
  obtain ⟨j,hj⟩ := not_forall.mp (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem chartBad_none :
    (chartBadComponent C Q label none).card =
      (∑ a, (chartBadSlice C Q label a).card) * Fintype.card (Fin n → Fin n → ZMod N) := by
  rw [chartBadComponent, card_filter]
  simp only [chartBadSlice, card_filter]
  exact sum_columns (n := n) (N := N) (fun a v =>
    if (a.val • Q + label v).toMul.left (⊥ : PrimeSpectrum L) ∉ C.U then 1 else 0)
theorem chartBad_some (j : Fin n) :
    (chartBadComponent C Q label (some j)).card =
      N * (chartBadSlice C Q label 0).card * Fintype.card (Fin n → Fin n → ZMod N) := by
  let f : FullGrid (Fin n) N → ℕ := fun x =>
    if (label x.2.1).toMul.left (⊥ : PrimeSpectrum L) ∉ C.U then 1 else 0
  have h : (chartBadComponent C Q label (some j)).card = ∑ x, f x := by
    rw [← Equiv.sum_comp (swapGridColumn j) f, chartBadComponent, card_filter]
    rfl
  rw [h]
  have hs := sum_columns (n := n) (N := N) (fun _ v =>
    if (label v).toMul.left (⊥ : PrimeSpectrum L) ∉ C.U then 1 else 0)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rw [chartBadSlice, card_filter]
  simp only [Fin.val_zero, zero_smul, zero_add]
  exact hs

end
end Q484.Readout

