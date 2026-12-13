import HistoryHit

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History E949.Ranked
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}
    {x y : ι → ℚ} {j : ↥P.coords} {U : Set (↥P.coords → ℚ)}

theorem rank_subtype (K : Data ι α) (P : Piece ι) (D : Finset (frame K P).coord) :
    rank K.ht K.pair (D.image (Subtype.val : ↥P.coords → ι)) =
      rank (frame K P).ht (frame K P).pair D := by
  have inj : Function.Injective (Subtype.val : ↥P.coords → ι) := Subtype.val_injective
  unfold rank
  simp only [Finset.sup_image, Function.comp_def, inj.eq_iff]
  <;> rfl

theorem global_rank_mono (K : Data ι α) {D E : Finset ι} (sub : D ⊆ E) :
    rank K.ht K.pair D ≤ rank K.ht K.pair E := by
  unfold rank
  apply sup_le_sup
  · exact Finset.sup_le fun _ hi => Finset.le_sup (f := K.ht) (sub hi)
  · apply Finset.sup_le
    intro i hi
    apply le_trans _ (Finset.le_sup (f := fun j => E.sup fun k =>
      if j = k then ⊥ else K.pair j k) (sub hi))
    exact Finset.sup_le fun _ hk =>
      Finset.le_sup (f := fun k => if i = k then ⊥ else K.pair i k) (sub hk)

theorem below_root {R : Finset ι}
    (supported : ∀ u ∈ U, ∀ i : ↥P.coords, u i ≠ 0 → i.val ∈ R)
    (leaf : ∀ i ∈ P.coords \ Q.coords, rank K.ht K.pair R < K.ht i)
    (i : ↥P.coords) (hi : i.val ∉ Q.coords) : Below (frame K P) U i := by
  letI : Fintype (frame K P).coord := P.finite.fintype
  have inc : (active U).image (Subtype.val : ↥P.coords → ι) ⊆ R := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨u,hu,hn⟩ := mem_active.mp ha
    exact supported u hu a hn
  have bound := global_rank_mono K inc
  have eq := rank_subtype K P (active U)
  exact lt_of_le_of_lt (eq.symm.le.trans bound) (leaf i.val ⟨i.property,hi⟩)

theorem Mirror.root_hit (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q)
    (clear : Clear K P Q) (tall : Tall K P Q)
    (same : ∀ i : ↥P.coords, K.ht i.val = K.ht (f i).val)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (priv : j.val ∉ Q.coords)
    (danger : Danger (frame K P) (pull Subtype.val x) j U)
    {R : Finset ι}
    (supported : ∀ u ∈ U, ∀ i : ↥P.coords, u i ≠ 0 → i.val ∈ R)
    (leaf : ∀ i ∈ P.coords \ Q.coords, rank K.ht K.pair R < K.ht i) :
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ x+y ∈ T.spectrum :=
  m.hit p q clear tall same hx hy correspond priv danger
    (below_root (Q := Q) supported leaf)

#print axioms Mirror.root_hit
end E949.External

