import Q473Plus.Cad.UnboundedTangent
import Q473Plus.Cad.CanonicalCore
import Q473Plus.Cad.NormalizedPower
import Q473Plus.Cad.FiberSheets
open MeasureTheory Set Filter Topology NormedSpace
namespace Q473Plus.Cad
inductive SheetAction {B : Type} [Group B] (b : B) (d : ℕ → ℕ)
    {S : ℕ → Type} [∀ j, Fintype (S j)] (σ : ∀ j, Equiv.Perm (S j)) : Prop where
  | ofLoop {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [SecondCountableTopology ℚ_[p]] {G A : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

{L : Type} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

    (hr : 0 < (expSeries ℚ_[p] A).radius)
    [ZeroDimensionalSpace G] (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (γ : G) (H : Subgroup G)
    (hst : ∀ g : G, ∀ Y ∈ tangentCore ℚ_[p] ρ H, adjointMatrix ρ g Y ∈ tangentCore ℚ_[p] ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (act : L ≃ₗ⁅ℚ⁆ L) (ha : ∀ x, f (act x) = adjointMatrix ρ γ (f x))
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hclosed : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (e : ∀ j, S j ≃ G ⧸ T j)
    (equiv : ∀ j y, e j (σ j y) = γ • e j y)
    (degree : ∀ j, d j = Fintype.card (S j))
    (u : B →* Equiv.Perm (retainedSum (rationalCore p ρ H f hbr span)))
    (faithful : Function.Injective u) (compat : ∀ x, (u b x).val = act x.val) : SheetAction b d σ

theorem SheetAction.decay {B : Type} [Group B] {b : B} {d : ℕ → ℕ}
    {S : ℕ → Type} [∀ j, Fintype (S j)] {σ : ∀ j, Equiv.Perm (S j)}
    (h : SheetAction b d σ) (growth : Tendsto d atTop atTop) (a : ℕ) (ne : b ^ a ≠ 1) :
    Tendsto (fun j => ((Volume.fixedSheets (σ j) a).card : ℝ) / d j) atTop (𝓝 0) := by
  cases h with
  | ofLoop hr ρ he γ H hst f hbr span act ha T hclosed ht heq e equiv degree u faithful compat =>
    have hc := isClosed_iInter hclosed
    rw [heq] at hc
    have gidx : Tendsto (fun j => (T j).index) atTop atTop := growth.congr' (by
      filter_upwards with j
      rw [degree,Fintype.card_congr (e j),← Nat.card_eq_fintype_card]; rfl)
    have proper := unbounded_tangent hr ρ he H T hclosed ht heq gidx
    have move := loop_detection ρ γ H f act ha b _ (rationalCore_mem ρ H f hbr span) u faithful compat a ne
    obtain ⟨D,hd,P,hT,hn⟩ := loop_witness ρ γ H hst f hbr span proper act ha a move
    have htop := fun x => span.le (Submodule.subset_span (Set.mem_range_self (f := f) x))
    apply (normalized_fixed_power hr ρ he γ H hc hst f hbr htop D hd act ha P hT a hn
      T hclosed ht heq).congr'
    filter_upwards with j
    rw [degree, sheets_equiv (e j) (σ j) (MulAction.toPermHom _ _ γ) (equiv j) a,
        Fintype.card_congr (e j)]
end Q473Plus.Cad
