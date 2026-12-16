import Q473Plus.CoinvariantOrder
import Q473Plus.Surface.BracketAction
import Q473Plus.Surface.BracketRelative
import Q473Plus.Exact.ClosedBracket
import Q473Plus.Exact.LogImage

namespace Q473Plus.Surface
open Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473Plus.Exact
noncomputable section

variable {R I : Type*} [CommRing R]

def frameEmbedding {P : Submodule R (Fin 4 → R)} (E : (Fin 4 → R) ≃ₗ[R] P) :=
  P.subtype.comp E.toLinearMap

/-- On the integral lattice the unit factor in exp(Y)-1 leaves the
joint image unchanged. Only generation of the log lattice is needed. -/
theorem surface_difference_image (D t c a b v w r : R)
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w)
    (A : I → Module.End R (Fin 4 → R)) (log : I → Matrix (Fin 4) (Fin 4) R)
    (U : I → (Fin 4 → R) ≃ₗ[R] (Fin 4 → R))
    (span : Submodule.span R (Set.range log) =
      (surfaceF D t c a b).map (r • LinearMap.id))
    (factor : ∀ i X, (E (A i X - X)).val = log i *ᵥ (E (U i X)).val) :
    (differenceLattice A).map (frameEmbedding E) =
      (surfaceProduct D t c a b v w).map (r • LinearMap.id) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,differenceLattice,iSup_le_iff]
    rintro i _ ⟨X,rfl⟩
    change (E (A i X-X)).val ∈ (surfaceProduct D t c a b v w).map (r • LinearMap.id)
    rw [factor]
    have mem : log i ∈ (surfaceF D t c a b).map (r • LinearMap.id) := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨M,hM,eq⟩ := mem
    rw [← eq]
    refine ⟨M *ᵥ (E (U i X)).val,
      Submodule.subset_span ⟨M,hM,_,(E (U i X)).property,rfl⟩,?_⟩
    simp [smul_mulVec]
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨M,hM,Y,hY,rfl⟩
    let T := (differenceLattice A).map (frameEmbedding E)
    let eval : Matrix (Fin 4) (Fin 4) R →ₗ[R] (Fin 4 → R) :=
      { toFun := fun N => N *ᵥ Y
        map_add' := fun _ _ => add_mulVec _ _ _
        map_smul' := fun _ _ => smul_mulVec _ _ _ }
    have le : (surfaceF D t c a b).map (r • LinearMap.id) ≤ T.comap eval := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let X := (U i).symm (E.symm ⟨Y,hY⟩)
      have hX : A i X - X ∈ differenceLattice A :=
        (le_iSup (fun j => LinearMap.range (A j - LinearMap.id)) i)
          (LinearMap.mem_range_self _ X)
      change log i *ᵥ Y ∈ T
      refine ⟨_,hX,?_⟩
      change (E (A i X-X)).val = _
      rw [factor]
      simp [X]
    have h : (r • M) *ᵥ Y ∈ T := le ⟨M,hM,rfl⟩
    rw [smul_mulVec] at h
    exact h

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem surface_coinvariant_index (D c a b v w : ℤ_[p]) (L j : ℕ)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (A : I → Module.End ℤ_[p] (Fin 4 → ℤ_[p]))
    (log : I → Matrix (Fin 4) (Fin 4) ℤ_[p])
    (U : I → (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 4 → ℤ_[p]))
    (span : Submodule.span ℤ_[p] (Set.range log) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (factor : ∀ i X, (E (A i X - X)).val = log i *ᵥ (E (U i X)).val) :
    (differenceLattice A).toAddSubgroup.index =
      ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
  let f := (frameEmbedding E).toAddMonoidHom
  have inj : Function.Injective f := fun _ _ h => E.injective (Subtype.ext h)
  have hr : f.range = (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,rfl⟩
      exact (E Y).property
    · intro hX
      exact ⟨E.symm ⟨X,hX⟩,congrArg Subtype.val (E.apply_symm_apply ⟨X,hX⟩)⟩
  have hm : (differenceLattice A).toAddSubgroup.map f =
      (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map (fourScale p j) :=
    congrArg Submodule.toAddSubgroup
      (surface_difference_image D _ c a b v w ((p : ℤ_[p])^j) E A log U span factor)
  rw [← hm,← hr,← AddSubgroup.index_comap]
  have eq : ((differenceLattice A).toAddSubgroup.map f).comap f =
      (differenceLattice A).toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,hY,eq⟩
      exact inj eq ▸ hY
    · exact fun h => ⟨X,h,rfl⟩
  rw [eq]

theorem primary_surface_relative (A : AbelianVariety K)
    (B : LayerCoordinates p (Fin 4) A.Points) (h : ℕ) [Finite (PrimaryTower A p h)]
    (D c a b v w : ℤ_[p]) (L j : ℕ)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
      Matrix (Fin 4) (Fin 4) ℤ_[p])
    (U : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
      (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 4 → ℤ_[p]))
    (span : Submodule.span ℤ_[p] (Set.range log) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (factor : ∀ i X, (E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
      - X)).val = log i *ᵥ (E (U i X)).val) :
    Nat.card (PrimaryTower A p h) =
      ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
  rw [primary_index A B h]
  exact surface_coinvariant_index D c a b v w L j E
    (integralTranspose (LayerCoordinates.representation (Gal K) B).range h) log U span factor

end
end Q473Plus.Surface

