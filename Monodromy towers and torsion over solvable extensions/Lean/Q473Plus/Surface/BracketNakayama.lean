import Q473Plus.Surface.BracketCoinvariants

namespace Q473Plus.Surface
open Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473Plus.Exact

variable {R I : Type*} [CommRing R]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem difference_image_le (E : V →ₗ[R] W) (A : I → Module.End R V) (T : Submodule R W) :
    (differenceLattice A).map E ≤ T ↔ ∀ i X, E (A i X-X) ∈ T := by
  rw [Submodule.map_le_iff_le_comap,differenceLattice,iSup_le_iff]
  constructor
  · exact fun h i X => h i (LinearMap.mem_range_self _ X)
  · rintro h i _ ⟨X,rfl⟩
    exact h i X

theorem difference_image_near (E : V →ₗ[R] W) (A B : I → Module.End R V)
    (T : Submodule R W) (J : Ideal R) (small : J ≤ Ring.jacobson R) (fg : T.FG)
    (eq : (differenceLattice B).map E = T)
    (err : ∀ i X, E (A i X-X) - E (B i X-X) ∈ J • T) :
    (differenceLattice A).map E = T := by
  apply le_antisymm
  · apply (difference_image_le E A T).mpr
    intro i X
    have h : J • T ≤ T := Submodule.smul_le_right
    have b := (difference_image_le E B T).mp eq.le i X
    exact (T.sub_mem_iff_left b).mp (h (err i X))
  · apply Submodule.le_of_le_smul_of_le_jacobson fg small
    have step : T ≤ (differenceLattice A).map E ⊔ J • T := by
      have h : (differenceLattice B).map E ≤ (differenceLattice A).map E ⊔ J • T := by
        apply (difference_image_le E B _).mpr
        intro i X
        refine Submodule.mem_sup.mpr ⟨_,(difference_image_le E A _).mp le_rfl i X,
          _,(J • T).neg_mem (err i X),?_⟩
        abel
      exact eq ▸ h
    exact step

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem surface_near_image (D c a b v w : ℤ_[p]) (L j : ℕ) (hj : 4*L ≤ j)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (A : I → Module.End ℤ_[p] (Fin 4 → ℤ_[p]))
    (log : I → Matrix (Fin 4) (Fin 4) ℤ_[p])
    (span : Submodule.span ℤ_[p] (Set.range log) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (err : ∀ i X, (E (A i X-X)).val - log i *ᵥ (E X).val ∈
      Ideal.span {(p : ℤ_[p])} •
        (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id)) :
    (differenceLattice A).map (frameEmbedding E) =
      (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id) := by
  have mem (i : I) : log i ∈ scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j := by
    rw [← span]
    exact Submodule.subset_span ⟨i,rfl⟩
  let B := fun i => frameAction E (log i)
    (scaled_preserves D c a b (p : ℤ_[p]) v w L j hj (mem i)) + LinearMap.id
  have fac (i : I) (X : Fin 4 → ℤ_[p]) : (E (B i X-X)).val = log i *ᵥ (E X).val := by
    simp only [B,LinearMap.add_apply,LinearMap.id_apply,add_sub_cancel_right,frameAction_eq]
  have small : Ideal.span {(p : ℤ_[p])} ≤ Ring.jacobson ℤ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
  apply difference_image_near (frameEmbedding E) A B _ _ small (IsNoetherian.noetherian _)
  · exact surface_difference_image D _ c a b v w ((p : ℤ_[p])^j) E B log
      (fun _ => LinearEquiv.refl ℤ_[p] _) span fac
  · intro i X
    change (E (A i X-X)).val - (E (B i X-X)).val ∈
      Ideal.span {(p : ℤ_[p])} •
        (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id)
    rw [fac]
    exact err i X

theorem surface_index_near (A : AbelianVariety K)
    (B : LayerCoordinates p (Fin 4) A.Points) (h : ℕ)
    (D c a b v w : ℤ_[p]) (L j : ℕ) (hj : 4*L ≤ j)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
      Matrix (Fin 4) (Fin 4) ℤ_[p])
    (span : Submodule.span ℤ_[p] (Set.range log) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (err : ∀ i X, (E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
      - X)).val - log i *ᵥ (E X).val ∈ Ideal.span {(p : ℤ_[p])} •
        (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id)) :
    (integralCoinvariants (LayerCoordinates.representation (Gal K) B).range h).toAddSubgroup.index =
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
  let T := integralCoinvariants (LayerCoordinates.representation (Gal K) B).range h
  have hm : T.toAddSubgroup.map f =
      (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map (fourScale p j) :=
    congrArg Submodule.toAddSubgroup
      (surface_near_image D c a b v w L j hj E
        (integralTranspose (LayerCoordinates.representation (Gal K) B).range h) log span err)
  rw [← hm,← hr,← AddSubgroup.index_comap]
  have eq : (T.toAddSubgroup.map f).comap f = T.toAddSubgroup := by
    ext X
    constructor
    · rintro ⟨Y,hY,eq⟩
      exact inj eq ▸ hY
    · exact fun h => ⟨X,h,rfl⟩
  rw [eq]

end Q473Plus.Surface

