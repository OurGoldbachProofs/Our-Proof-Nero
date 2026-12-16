import Q473Plus.Surface.InitialCount

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology
variable {K : Type} [Field K] (A : AbelianVariety K)
    {F : Type*} [Group F] [TopologicalSpace F] {p : ℕ} [Fact p.Prime]

def standardPlace (p : ℕ) [Fact p.Prime] (ρ : Gal K →* F) : Prop :=
  ∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) (e : F ≃* G)
    (C : LayerCoordinates p (Fin 4) A.Points), Continuous e ∧ standardDualGroup G ∧
    G.subtype.comp (e.toMonoidHom.comp ρ) = LayerCoordinates.representation (Gal K) C

theorem selected_place [CompactSpace F] (ρ : Gal K →* F) (place : standardPlace A p ρ)
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    {q : ℕ} (hp : selectedPrime q p) (hq : 2 ≤ q) (a L : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ V : Subgroup F, IsOpen (V : Set F) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
      ∀ (E : IntermediateField K (AlgebraicClosure K)) [NumberField ↥E]
        (B : PullbackModel A (baseSpecMap E)), E.fixingSubgroup.map ρ = V →
        ∀ h : ℕ, Nat.card (PrimaryTower B.variety p h) =
          p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  obtain ⟨G,e,C,ct,symp,action⟩ := place
  letI : CompactSpace G := e.surjective.compactSpace ct
  have H := all_selected_count C G (e.toMonoidHom.comp ρ) action symp analytic bch hp hq a L

  filter_upwards [H] with r hr
  obtain ⟨U,op,sq,readout⟩ := hr
  refine ⟨U.comap e.toMonoidHom,op.preimage ct,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := sq ⟨e x.val,x.property⟩
    refine ⟨⟨e.symm y.val,show e (e.symm y.val) ∈ U by rw [e.apply_symm_apply]; exact y.property⟩,?_⟩
    apply Subtype.ext
    apply e.injective
    change e ((e.symm y.val)^2) = e x.val
    rw [map_pow,e.apply_symm_apply]
    exact congrArg Subtype.val hy
  · intro E _ B eq
    apply readout E B
    ext u
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      have h : ρ σ ∈ U.comap e.toMonoidHom := by rw [← eq]; exact ⟨σ,hσ,rfl⟩
      exact h
    · intro hu
      have h : e.symm u ∈ E.fixingSubgroup.map ρ := by
        rw [eq]
        change e (e.symm u) ∈ U
        rwa [e.apply_symm_apply]
      obtain ⟨σ,hσ,hs⟩ := h
      refine ⟨σ,hσ,?_⟩
      change e (ρ σ) = u
      rw [hs,e.apply_symm_apply]

end Q473Plus.Surface

