import Q473Plus.Effect.SearchedChart
import Q473Plus.Effect.OrbitDescent
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds

variable {R k : Type} [Encodable R] [Field k] [CharZero k] [IsAlgClosed k] {p m d : ℕ}

theorem count_moduli {Y Γ : Type*} [Finite Γ]
    (count : Count) (c : R → k) (one : R) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode R p → Bool) (witness : ∃ c, check c = true)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (degree : Module.finrank ℚ K ≤ e * Nat.card Γ)
    (valid : (Fin p → k) → Prop) (orbit : (Fin p → k) → (Fin p → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (present : Y → Fin p → k) (hp : ∀ y, valid (present y))
    (distinct : ∀ y z, orbit (present y) (present z) → y = z)
    (fixed : ∀ y (σ : k ≃ₐ[K] k), orbit (σ ∘ present y) (present y))
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin p → Ω) → Prop) (o : (Fin p → Ω) → (Fin p → Ω) → Prop)
        (B : PresentationCode R p),
        (∀ A, check A = true → acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W) :
    Finite Y ∧ Nat.card Y ≤ presentationBound one check witness m d := by
  refine count_searched count c one hone K hc check witness e he ρ hρ degree ?_ ?_
  · exact fun A h => rational_orbits K c hc ((qe A).mp h) present hp distinct fixed
  · intro A h b hb L _ _ z hz
    obtain ⟨Ω,hΩ,ha,hcl,f,v,o,B,all,model,gt⟩ := geometry L
    exact acceptable.general c one hone (all A h) model f gt b hb z hz

end Q473Plus.Effect.Atlas
