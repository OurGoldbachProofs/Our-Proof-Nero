import Q484.Perimeter.External
import Q484.Spectral.SharedNonzero
import Q484.Spectral.FullDiagonal
import Q484.Spectral.IncidentProduct

namespace Q484.Perimeter
open Q484.Spectral Real
open scoped Classical

variable {S ι J : Type} [Fintype S] [Fintype J] {D : S → Type}
    (e : ι ≃ (∀ i, D i)) (support : J → Set S) (anchor : ∀ j, ↥(support j))
    (A : J → Type) [∀ j, Fintype (A j)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Y : ι → ℝ)
    (ha : ∀ j, 0 < Fintype.card (A j))
    (hY : ∀ x, (Y x : ℂ) = ∏ j, if ∀ i (h : i ∈ support j),
        read i (e x i) j h =
          read (anchor j).val (e x (anchor j).val) j (anchor j).property
      then 1 else 0)

include ha hY in
theorem shared_binary : Y ≠ 0 ∧ ∀ x, Y x = 0 ∨ Y x = 1 := by
  refine ⟨sharedProduct_nonzero e support anchor A read Y ha ?_, ?_⟩
  · intro x
    rw [hY]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | contradiction
  intro x
  by_cases hz : Y x = 0
  · exact Or.inl hz
  right
  apply Complex.ofReal_injective
  rw [hY, Complex.ofReal_one]
  refine Finset.prod_eq_one fun j _ => ite_eq_left ?_
  intro i hi
  by_contra hne
  apply hz
  apply Complex.ofReal_injective
  rw [hY, Complex.ofReal_zero]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact ite_eq_right (fun h => hne (h i hi))

variable [DecidableEq S] [∀ i, Fintype (D i)]

include hY in
theorem shared_multiplicative (P : OrdinarySystem S) :
    P.value D (fun x => (Y (e.symm x) : ℂ)) =
      ∏ j, P.value (fun i => i ∈ support j → A j) (fullDiagonal (support j) (A j)) := by
  let d := fun j i => i ∈ support j → A j
  let V := fun j => fullDiagonal (support j) (A j)
  have he : (fun x => (Y (e.symm x) : ℂ)) =
      (fun x => siteProduct (d := d) V (fun i => read i (x i))) := by
    funext x
    rw [hY, Equiv.apply_symm_apply]
    unfold siteProduct
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold V fullDiagonal
    have h : (∀ i (hi : i ∈ support j), read i (x i) j hi =
        read (anchor j).val (x (anchor j).val) j (anchor j).property) ↔
        ∃ a : A j, ∀ i (hi : i ∈ support j), read i (x i) j hi = a := by
      constructor
      · exact fun hh => ⟨_, hh⟩
      · rintro ⟨a, hh⟩ i hi
        exact (hh i hi).trans (hh _ (anchor j).property).symm
    by_cases ha : ∃ a : A j, ∀ i (hi : i ∈ support j), read i (x i) j hi = a
    · rw [ite_eq_left (h.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (mt h.mp ha), ite_eq_right ha]
  rw [he, ← P.mult J d V]
  exact P.relabel (D := D) (E := fun i => ∀ j, d j i) read (siteProduct (d := d) V)

include ha hY in
theorem shared_price_at {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane Δ) (hG : G.diagonals) (flat : ExternalFlatPrice Δ)
    (p : S → ℝ × ℝ) (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) :
    Δ (Set.range p) *
        (log ((G.atSites S p hp ap).value D (fun x => (Y (e.symm x) : ℂ))) / log 2) =
      ∑ j, (log (Fintype.card (A j) : ℝ) / log 2) * Q484.Tensor.δ (p '' support j) := by
  letI : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.mp (ha j)
  rw [shared_multiplicative e support anchor A read Y hY (G.atSites S p hp ap)]
  have hn : ∀ j ∈ (Finset.univ : Finset J),
      (G.atSites S p hp ap).value (fun i => i ∈ support j → A j)
        (fullDiagonal (support j) (A j)) ≠ 0 :=
    fun j _ => (fullDiagonal_positive (G.atSites S p hp ap) (support j) (A j)).ne'
  rw [Real.log_prod hn, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (support j).Nonempty := ⟨_, (anchor j).property⟩
  rw [hG S p hp ap (support j) hj (A j),
    flat _ ((Set.toFinite (support j)).image p) (hj.image p), mul_comm]

end Q484.Perimeter

namespace Q484.Perimeter
open Q484.Spectral Real
open scoped Classical

/-- The supremum in fullComparison is over a constant family of prices. -/
theorem shared_price {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}
    (G : Γ → WholePlane Δ) (hG : ∀ γ, (G γ).diagonals) (flat : ExternalFlatPrice Δ)
    {S : Type} [Fintype S] [DecidableEq S]
    (p : S → ℝ × ℝ) (hp : Function.Injective p) (ap : 0 < Δ (Set.range p))
    {ι J : Type} [Fintype J] {D : S → Type} [∀ i, Fintype (D i)]
    (e : ι ≃ (∀ i, D i)) (support : J → Set S) (anchor : ∀ j, ↥(support j))
    (A : J → Type) [∀ j, Fintype (A j)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Y : ι → ℝ)
    (ha : ∀ j, 0 < Fintype.card (A j))
    (hY : ∀ x, (Y x : ℂ) = ∏ j, if ∀ i (h : i ∈ support j),
        read i (e x i) j h =
          read (anchor j).val (e x (anchor j).val) j (anchor j).property
      then 1 else 0) :
    (⨆ γ, Δ (Set.range p) *
        (log (((G γ).atSites S p hp ap).value D (fun x => (Y (e.symm x) : ℂ))) / log 2)) =
      ∑ j, (log (Fintype.card (A j) : ℝ) / log 2) * Q484.Tensor.δ (p '' support j) := by
  have h (γ : Γ) := shared_price_at e support anchor A read Y ha hY
    (G γ) (hG γ) flat p hp ap
  simp only [h, iSup, Set.range_const, csSup_singleton]

end Q484.Perimeter
