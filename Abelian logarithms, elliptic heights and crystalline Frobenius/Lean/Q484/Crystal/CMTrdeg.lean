import Q484.Crystal.CM

namespace Q484.Crystal

open Cardinal
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem cm_subfield_trdeg (x : K) (E : IntermediateField F K)
    (hle : E ≤ IntermediateField.adjoin F {x}) : Algebra.trdeg F E ≤ 1 := by
  let D := IntermediateField.adjoin F ({x} : Set K)
  let y : D := ⟨x, IntermediateField.subset_adjoin F _ (Set.mem_singleton x)⟩
  have he : (IntermediateField.adjoin F ({y} : Set D)).map D.val = D := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F ({y} : Set D)) D := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : K) ∈ (IntermediateField.adjoin F ({y} : Set D)).map D.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := D.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin F ({y} : Set D))
  have hd : Algebra.trdeg F D ≤ 1 := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({y} : Set D)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.univ : Set E)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : a ∈ IntermediateField.adjoin F (Set.univ : Set E) :=
      IntermediateField.subset_adjoin F _ (Set.mem_univ _)
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin F (Set.univ : Set E))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.univ : Set E)
  let f : E →ₐ[F] D := IntermediateField.inclusion hle
  have hi := hb.1.map' (f := f) f.injective
  rw [← hb.cardinalMk_eq_trdeg]
  simpa using hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hd)

local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem cm_matrix_trdeg (F : Type*) [Field F] [Algebra F K]
    (J P Q A T : M₂) {a b q : K} (hab : a ≠ b)
    (h : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J)
    (hq : q ∈ (⊥ : IntermediateField F K)) (hn : q ≠ 0) (hs : J * J = q • (1 : M₂))
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (hr : Q ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (ha : A ∈ Subring.closure (insert J (cmMatrices (⊥ : IntermediateField F K).toSubfield : Set M₂)))
    (ht : T = Q * A * P) :
    Algebra.trdeg F (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) ≤ 1 := by
  let D := IntermediateField.adjoin F ({J 0 1} : Set K)
  let C := (⊥ : IntermediateField F K).toSubfield
  have hle : Subfield.closure ((C : Set K) ∪ {J 0 1}) ≤ D.toSubfield := by
    apply Subfield.closure_le.mpr
    intro x hx
    rcases hx with h₁ | h₂
    · exact (show (⊥ : IntermediateField F K) ≤ D from bot_le) h₁
    · exact IntermediateField.subset_adjoin F _ h₂
  have hA := cm_single_generator C J hab h hq hn hs ha
  have hD : A ∈ cmMatrices D.toSubfield := fun i j => hle (hA i j)
  have hC : C ≤ D.toSubfield := fun _ hx =>
    (show (⊥ : IntermediateField F K) ≤ D from bot_le) hx
  have hP : P ∈ cmMatrices D.toSubfield := fun i j => hC (hp i j)
  have hQ : Q ∈ cmMatrices D.toSubfield := fun i j => hC (hr i j)
  have hT : T ∈ cmMatrices D.toSubfield := by
    rw [ht]
    exact (cmMatrices _).mul_mem ((cmMatrices _).mul_mem hQ hD) hP
  apply cm_subfield_trdeg (J 0 1)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨ij, rfl⟩
  exact hT ij.1 ij.2

end Q484.Crystal
