import Q473Plus.Surface.OpenCount

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology

theorem open_field {K L G : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Group G] [TopologicalSpace G] (ρ : (L ≃ₐ[K] L) →* G) (cont : Continuous ρ)
    (sur : Function.Surjective ρ) (V : Subgroup G) (op : IsOpen (V : Set G)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ E.fixingSubgroup.map ρ = V := by
  let U : OpenSubgroup (L ≃ₐ[K] L) := ⟨V.comap ρ,op.preimage cont⟩
  let D : ClosedSubgroup (L ≃ₐ[K] L) := ⟨U.toSubgroup,U.isClosed⟩
  let E := IntermediateField.fixedField U.toSubgroup
  have eq : E.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField D
  refine ⟨E,(InfiniteGalois.isOpen_iff_finite E).mp ?_,?_⟩
  · rw [eq]
    exact U.isOpen
  · rw [eq]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      obtain ⟨y,rfl⟩ := sur x
      exact ⟨y,hx,rfl⟩

theorem surface_total {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace M]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* G)
    (cont : Continuous ρ) (sur : Function.Surjective ρ)
    (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)
    (symp : standardDualGroup M) (sub : G ≤ M) (op : IsOpen {g : M | g.val ∈ G})
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E] (B : PullbackModel A (baseSpecMap E)) (h : ℕ), 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h) := by
  letI : CompactSpace G := sur.compactSpace cont
  filter_upwards [open_principal_count C G ρ action M symp sub op analytic bch
    (by omega) L hL] with r hr
  obtain ⟨V,vo,_,readout⟩ := hr
  obtain ⟨E,fin,img⟩ := open_field ρ cont sur V vo
  refine ⟨E,fin,?_⟩
  intro _ B
  exact readout E B img

end Q473Plus.Surface


