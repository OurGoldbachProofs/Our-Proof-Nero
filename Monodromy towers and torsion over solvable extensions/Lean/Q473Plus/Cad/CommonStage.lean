import Q473Plus.Cad.StageAction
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
theorem common_stage [SecondCountableTopology G] (ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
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
      (∀ n (g : T b), g.val ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span) →
        ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q) ∧
      ∀ {ι B : Type} [Group B] (z : ι → B) {S : ℕ → Type} [∀ j, Fintype (S j)]
        (σ : ι → ∀ j, Equiv.Perm (S j)) (γ : ι → T b) (act : ι → L ≃ₗ⁅ℚ⁆ L)
        (e : ∀ j, S j ≃ T b ⧸ (T (b+j)).comap (T b).subtype)
        (w : B →* Equiv.Perm (retainedSum (rationalCore p ρ H f hbr span))),
        (∀ i x, f (act i x) = adjointMatrix ρ (γ i).val (f x)) →
        (∀ i j y, e j (σ i j y) = γ i • e j y) →
        Function.Injective w → (∀ i x, (w (z i) x).val = act i x.val) →
        (∀ j, 0 < Fintype.card (S j)) ∧ Tendsto (fun j => Fintype.card (S j)) atTop atTop ∧
        ∀ i, SheetAction (z i) (fun j => Fintype.card (S j)) (σ i) := by
  filter_upwards [stable_sheets ρ he hr H T op anti eq u br range f hbr span growth dense,
    stage_action ρ he hr H T op anti eq u br range f hbr span growth dense] with b h st
  refine ⟨h.2.2,?_⟩
  intro ι B inst z S fi σ γ act e w ha equiv inj compat
  refine ⟨fun j => Fintype.card_pos_iff.mpr ⟨(e j).symm (QuotientGroup.mk 1)⟩,?_,
    fun i => st (z i) (σ i) (γ i) (act i) (ha i) e (equiv i) w inj (compat i)⟩
  apply h.1.congr'
  filter_upwards with j
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (e j)]
  rfl
end Q473Plus.Cad
