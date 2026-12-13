import HistoryMirror
open E949.External E949.Restriction E949.Restriction.Padding E949.Ranked
open scoped Classical
namespace E949.Enc
variable {ι α : Type} [LinearOrder α] [OrderBot α]

def mirrorRel (K : Data ι α) (i j k : ι) :=
  if i = j then K.ht i < K.ht k else K.pair i j < K.ht k

theorem rank_mirror (K : Data ι α) (P : Piece ι) {n : ℕ}
    (a : Fin n ≃ ↥P.coords) (pos : ∀ i, ⊥ < K.ht i) (k : Fin n) (D : Finset (Fin n)) :
    rank (frame K P).ht (frame K P).pair (@Finset.image (Fin n) (↥P.coords) (fun x y => Classical.propDecidable (x = y)) a D) < (frame K P).ht (a k) ↔
      ∀ i ∈ D, ∀ j ∈ D, mirrorRel K (a i).val (a j).val (a k).val := by
  have hb : ⊥ < (frame K P).ht (a k) := pos _
  simp only [rank, sup_lt_iff, Finset.sup_image,Function.comp_def,
    Finset.sup_lt_iff hb]
  constructor
  · rintro ⟨h1,h2⟩ i hi j hj
    unfold mirrorRel
    split
    · exact h1 i hi
    · rename_i h
      have e := h2 i hi j hj
      rw [ite_eq_right (fun he => h (congrArg Subtype.val he))] at e
      exact e
  · intro h
    constructor
    · intro i hi
      simpa [mirrorRel] using h i hi i hi
    · intro i hi j hj
      split
      · exact hb
      · rename_i ne
        have e := h i hi j hj
        unfold mirrorRel at e
        rw [ite_eq_right (fun he => ne (Subtype.ext he))] at e
        exact e

theorem mirror_of_compare (K : Data ι α) (P Q : Piece ι) {n : ℕ}
    (a : Fin n ≃ ↥P.coords) (b : Fin n ≃ ↥Q.coords)
    (pos : ∀ i, ⊥ < K.ht i)
    (cmp : ∀ i j k, mirrorRel K (a i).val (a j).val (a k).val ↔
      mirrorRel K (b i).val (b j).val (b k).val)
    (cl : ∀ i j k, (a k).val ∈ K.closure (a i).val (a j).val ↔
      (b k).val ∈ K.closure (b i).val (b j).val)
    (spec : pull a '' (frame K P).spectrum = pull b '' (frame K Q).spectrum)
    (common : ∀ i, (a i).val ∈ Q.coords → (a i).val = (b i).val) :
    Mirror K P Q (a.symm.trans b) (pull (a.symm.trans b).symm) := by
  constructor
  · apply extension_of_table (X := frame K P) (Y := frame K Q) a b _ spec
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j
      apply Bool.eq_iff_iff.mpr
      simp only [table,decide_eq_true_eq]
      simpa [mirrorRel,not_lt] using not_congr (cmp j j i)
    · funext i D
      apply Bool.eq_iff_iff.mpr
      simp only [table,decide_eq_true_eq]
      refine (rank_mirror K P a pos i D).trans (Iff.trans ?_ (rank_mirror K Q b pos i D).symm)
      exact ⟨fun h j hj k hk => (cmp j k i).mp (h j hj k hk),
        fun h j hj k hk => (cmp j k i).mpr (h j hj k hk)⟩
    · funext i j k
      apply Bool.eq_iff_iff.mpr
      simp only [table,decide_eq_true_eq]
      exact cl i j k
  · intro i hi
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
      (common (a.symm i) (by simpa using hi)).symm
#print axioms mirror_of_compare
end E949.Enc
