import Q473Plus.Effect.AtlasEnumeration
import Q473Plus.Effect.JointGraph
namespace Q473Plus.Effect.Atlas

variable {R k Ω Y U : Type} [Field k] [Field Ω] [Algebra k Ω] [AddCommGroup U]
    [Module Ω U] {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module Ω (V y)]
    {p : ℕ}

def acceptable (c : R → k) (valid : (Fin p → Ω) → Prop)
    (orbit : (Fin p → Ω) → (Fin p → Ω) → Prop) (D : PresentationCode R p) :=
  OrbitChecks valid (fun x => D.2.2.1.holds c x) orbit (Joint.relation D.2.2.2 c)

theorem framed_witness (c : R → k) (valid : (Fin p → Ω) → Prop)
    (orbit : (Fin p → Ω) → (Fin p → Ω) → Prop)
    (check : PresentationCode R p → Bool)
    (qe : ∀ D, check D = true ↔ acceptable c valid orbit D)
    (D : PresentationCode R p)
    (embed : ∀ y, (V y ≃ₗ[Ω] U) → (Fin p → Ω))
    (encode : Y → (Fin D.1 → Ω)) (hinj : Function.Injective encode)
    (frames : ∀ y, Nonempty (V y ≃ₗ[Ω] U))
    (change : ∀ y f (g : U ≃ₗ[Ω] U), orbit (embed y f) (embed y (f.trans g)))
    (reflect : ∀ y f q, orbit (embed y f) q → ∃ g : U ≃ₗ[Ω] U, embed y (f.trans g) = q)
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (complete : ∀ q, valid q ↔ ∃ y f, embed y f = q)
    (charts : ∀ x : Fin D.1 → Ω, D.2.2.1.holds c x ↔ x ∈ Set.range encode)
    (graph : ∀ q x, Joint.relation D.2.2.2 c q x ↔ framed embed encode q x) :
    ∃ d, check d = true := by
  refine ⟨D,(qe D).mpr ?_⟩
  have e₁ : valid = fun q => ∃ y f, embed y f = q := funext fun q => propext (complete q)
  have e₂ : (fun x : Fin D.1 → Ω => D.2.2.1.holds c x) = fun x => x ∈ Set.range encode :=
    funext fun x => propext (charts x)
  have e₃ : Joint.relation D.2.2.2 c = framed embed encode :=
    funext fun q => funext fun x => propext (graph q x)
  unfold acceptable
  rw [e₁,e₂,e₃]
  exact frame_checks embed encode hinj frames orbit change reflect forget

theorem search_correct [Encodable R] (c : R → k) (one : R) (valid : (Fin p → Ω) → Prop)
    (orbit : (Fin p → Ω) → (Fin p → Ω) → Prop)
    (check : PresentationCode R p → Bool)
    (qe : ∀ D, check D = true ↔ acceptable c valid orbit D)
    (witness : ∃ D, check D = true) :
    acceptable c valid orbit (findPresentation one check witness).val :=
  (qe _).mp (findPresentation one check witness).property

end Q473Plus.Effect.Atlas
