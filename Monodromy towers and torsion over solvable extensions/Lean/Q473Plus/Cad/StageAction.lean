import Q473Plus.Cad.StableSheets
import Q473Plus.Cad.SheetAction
open NormedSpace
open Set Filter LieAlgebra
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    [ZeroDimensionalSpace G]
theorem stage_action [SecondCountableTopology G] (ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) (T : ℕ → Subgroup G) (op : ∀ j, IsOpen (T j : Set G))
    (anti : Antitone T) (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (growth : Tendsto (fun j => (T j).index) atTop atTop)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)}) :
    ∀ᶠ b in atTop,
      ∀ {B : Type} [Group B] (z : B) {S : ℕ → Type} [∀ j, Fintype (S j)]
        (σ : ∀ j, Equiv.Perm (S j)) (γ : T b) (act : L ≃ₗ⁅ℚ⁆ L),
      (∀ x, f (act x) = adjointMatrix ρ γ.val (f x)) →
      ∀ e : ∀ j, S j ≃ T b ⧸ (T (b+j)).comap (T b).subtype,
      (∀ j y, e j (σ j y) = γ • e j y) →
      ∀ w : B →* Equiv.Perm (retainedSum (rationalCore p ρ H f hbr span)),
      Function.Injective w → (∀ x, (w z x).val = act x.val) →
      SheetAction z (fun j => Fintype.card (S j)) σ := by
  filter_upwards [stable_sheets ρ he hr H T op anti eq u br range f hbr span growth dense,
    stage_core ρ he.continuous H T op anti eq u br range f hbr span] with b st core
  intro B inst z S fi σ γ act ha e equiv w inj compat
  letI : CompactSpace (T b) := isCompact_iff_compactSpace.mp ((T b).isClosed_of_isOpen (op b)).isCompact
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have sc : SecondCountableTopology (T b) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have om : OpensMeasurableSpace (T b) := inferInstance
  letI : MeasurableMul₂ (T b) := by
    haveI : OpensMeasurableSpace ((T b) × (T b)) := Prod.opensMeasurableSpace
    exact ⟨continuous_mul.measurable⟩
  letI : ∀ j, Fintype (T b ⧸ (T (b+j)).comap (T b).subtype) := fun j => Fintype.ofEquiv (S j) (e j)
  have transfer (D : LieIdeal ℚ L) (h : D = rationalCore p ρ H f hbr span) :
      ∃ w' : B →* Equiv.Perm (retainedSum D), Function.Injective w' ∧
        ∀ x, (w' z x).val = act x.val := by
    subst D
    exact ⟨w,inj,compat⟩
  obtain ⟨w',inj',comp'⟩ := transfer _ core.1
  exact SheetAction.ofLoop hr (ρ.comp (T b).subtype) (he.comp Topology.IsEmbedding.subtypeVal)
    γ (H.comap (T b).subtype) st.2.1 f hbr (stage_span ρ (T b) (op b) f span)
    act ha (fun j => (T (b+j)).comap (T b).subtype)
    (fun j => ((T (b+j)).isClosed_of_isOpen (op _)).preimage continuous_subtype_val)
    (fun _ _ h => Subgroup.comap_mono (anti (Nat.add_le_add_left h b)))
    (tail_intersection T anti H eq b) e equiv (fun _ => rfl) w' inj' comp'
end Q473Plus.Cad
