import Q473Plus.WordResidual
import Q473Plus.WordTransfer
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_base_change (hn : 3 ≤ n) (A : AbelianVariety K)
    (C : LayerCoordinates p (Fin (2*n)) A.Points)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (cont : Continuous ρ) (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])
    (act : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (res : ∀ (l : ℕ) [Fact l.Prime], l ≠ p → wordResidual n A l ρ)
    (U : Subgroup (F p)) (op : IsOpen (U : Set (F p))) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E] (B : PullbackModel A (baseSpecMap E)),
      (∃ D : LayerCoordinates p (Fin (2*n)) B.variety.Points,
        (LayerCoordinates.representation (Gal ↥E) D).range = U.map j) ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion B.variety, l • x = 0 → x = 0 := by
  obtain ⟨E,fin,here,away⟩ := word_field_extension ρ cont sur p U op
  refine ⟨E,fin,?_⟩
  intro _ B
  constructor
  · refine ⟨_,(word_pullback_image E B C).trans ?_⟩
    rw [← act]
    ext x
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact ⟨ρ σ p,by rw [← here];exact ⟨σ,hσ,rfl⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      rw [← here] at hu
      obtain ⟨σ,hσ,rfl⟩ := hu
      exact ⟨σ,hσ,rfl⟩
  · intro l hl hne
    letI : Fact l.Prime := ⟨hl⟩
    exact word_no_other_prime ρ hn E B (res l hne) (away l hne)
end Q473Plus

