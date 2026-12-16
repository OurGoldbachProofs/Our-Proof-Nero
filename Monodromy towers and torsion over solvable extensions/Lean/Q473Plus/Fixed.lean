import Q473Plus.Layers
noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem reverse_fixed (h : ℕ) (x : A.Points) (hx : fixedAt (action A) h x) :
    ∀ σ ∈ (solvableLayer K h).fixingSubgroup, action A σ x = x := by
  let U : OpenSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨MulAction.stabilizer (Gal K) x, A.point_stabilizer_isOpen x⟩
  have : CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := inferInstance
  have : Finite ((AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : Subgroup.FiniteIndex U.toSubgroup := U.finiteIndex_of_finite_quotient
  let H : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨U.toSubgroup.normalCore, U.toSubgroup.normalCore_isClosed U.isClosed⟩
  have ho : IsOpen (H.toSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex U.toSubgroup.normalCore (U.toSubgroup.normalCore_isClosed U.isClosed)
  let E := IntermediateField.fixedField H.toSubgroup
  have hf : E.fixingSubgroup = U.toSubgroup.normalCore :=
    InfiniteGalois.fixingSubgroup_fixedField H
  obtain ⟨hfd,hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [hf]; exact ⟨ho, inferInstance⟩)
  have hd : Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h ≤
      E.fixingSubgroup := by
    rw [hf]
    exact Subgroup.normal_le_normalCore.mpr (fun σ hσ => hx σ hσ)
  have hl := le_solvableLayer K E (derivedSeries_eq_bot_of_le_fixingSubgroup E hd)
  intro σ hσ
  have hm := IntermediateField.fixingSubgroup_le hl hσ
  rw [hf] at hm
  exact U.toSubgroup.normalCore_le hm

end Q473Plus




