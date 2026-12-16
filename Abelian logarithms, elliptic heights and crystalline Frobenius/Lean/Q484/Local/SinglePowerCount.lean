import Q484.Local.ClosedTorsion
import Q484.Local.EmbeddingDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

def powerTorsionSource (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
    ∀ Z : Set (incidencePower (Fin k) A.variety).left,
      IsClosed Z → topologicalKrullDim Z ≤ d →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), (∀ i, u i ^ N = 1) →
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z → u ∈ T) ∧
        T.card ≤ C * N ^ (2*d)

private theorem preimageDimension_of_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (r : Y → X) (hf : Continuous f) (hr : Continuous r)
    (hl : Function.LeftInverse r f) (hu : Function.RightInverse r f) (Z : Set Y) :
    topologicalKrullDim (f ⁻¹' Z) ≤ topologicalKrullDim Z := by
  let g : (f ⁻¹' Z) → Z := fun x => ⟨f x.val, x.property⟩
  let t : Z → (f ⁻¹' Z) := fun y => ⟨r y.val, show f (r y.val) ∈ Z from
    (hu y.val).symm ▸ y.property⟩
  have ht : Continuous t := (hr.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have h : Function.LeftInverse t g := fun x => Subtype.ext (hl x.val)
  exact inducingDimension (h.isEmbedding ht hg).isInducing

set_option maxHeartbeats 800000 in
theorem closedTorsion_of_power {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L] (count : powerTorsionSource K L) :
    closedTorsionSource K L := by
  intro A s d
  refine ⟨?_, count A s d⟩
  intro Z hz hd
  let p : incidencePower (Fin 1) A.variety ⟶ A.variety :=
    Pi.π (fun _ : Fin 1 => A.variety) 0
  let r : A.variety ⟶ incidencePower (Fin 1) A.variety :=
    Pi.lift (fun _ : Fin 1 => 𝟙 A.variety)
  have hl : p ≫ r = 𝟙 _ := by
    apply Pi.hom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [p, r]
  have hu : r ≫ p = 𝟙 _ := by simp [p, r]
  have hdim := preimageDimension_of_inverse p.left r.left p.left.continuous r.left.continuous
    (fun x => congrArg (fun u : incidencePower (Fin 1) A.variety ⟶
      incidencePower (Fin 1) A.variety => u.left x) hl)
    (fun y => congrArg (fun u : A.variety ⟶ A.variety => u.left y) hu) Z
  obtain ⟨C,hC⟩ := count A s d 1 (p.left ⁻¹' Z) (hz.preimage p.left.continuous) (hdim.trans hd)
  refine ⟨C, fun N hN => ?_⟩
  obtain ⟨T,hT,hcard⟩ := hC N hN
  refine ⟨T.image (fun u => u 0), ?_, Finset.card_image_le.trans hcard⟩
  intro x hx hZ
  refine Finset.mem_image.mpr ⟨fun _ => x, hT _ (fun _ => hx) ?_, rfl⟩
  have he : Pi.lift (fun _ : Fin 1 => x) ≫ p = x := by simp [p]
  change (Pi.lift (fun _ : Fin 1 => x) ≫ p).left (⊥ : PrimeSpectrum L) ∈ Z
  rw [he]
  exact hZ

end Q484.Local
