import Q473Plus.Effect.BranchCount

namespace Q473Plus.Effect.Atlas

variable {R : Type} {n : ℕ} {F Ω : Type*} [Field F] [Field Ω]
  [Algebra F Ω] [IsAlgClosed Ω] [CharZero F]

/-- For a constructible graph it suffices to lift just the branch
containing the particular geometric tuple. The witnesses need not be unique. -/
theorem Test.quotient_fields {P α β : Type*}
    {equiv : P → P → Prop} {codes : P → (α → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (c : R → F) (one : R) (hone : c one = 1)
    (w : Fin n → Ω) (hw : a.holds c w) (source : α → Fin n) (target : β → Fin n)
    (sound : ∀ v : Fin n → Ω, a.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target)) :
    IntermediateField.adjoin F (Set.range (w ∘ source)) =
      IntermediateField.adjoin F (Set.range (w ∘ target)) := by
  obtain ⟨b,hb,he,hu⟩ := (charts_spec c w a one hone).mpr hw
  have sol : ∀ p ∈ b.eqs c, MvPolynomial.aeval w p = 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact he p hp
  obtain ⟨z,⟨hz,hsol⟩,_⟩ := exists_inverse_chart (b.eqs c) (b.invert.poly c) w sol hu
  rw [← hz]
  apply quotient_fields_eq hc hp (inverseChart (b.eqs c) (b.invert.poly c)) z hsol
    (some ∘ source) (some ∘ target)
  intro v hv
  exact sound (v ∘ some) (holds_of_closed a c one hone b hb v hv)



/-- A single quantified geometric statement about true chart points
suffices for every generated inverse chart. -/
theorem Test.all_closed_fields {P β : Type*} {r : ℕ}
    {equiv : P → P → Prop} {codes : P → (Fin n → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (graph : Test R (Fin r))
    (c : R → F) (one : R) (hone : c one = 1)
    (source : Fin n → Fin r) (target : β → Fin r)
    (total : ∀ x : Fin n → Ω, a.holds c x →
      ∃ w : Fin r → Ω, graph.holds c w ∧ w ∘ source = x)
    (sound : ∀ v : Fin r → Ω, graph.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (property : IntermediateField F Ω → Prop)
    (true_chart : ∀ p y, points p y → property (IntermediateField.adjoin F (Set.range y)))
    (b : Basic R (Fin n)) (hb : b ∈ a.charts one)
    (z : Option (Fin n) → Ω) (hz : z ∈ closedPoints (b.eqs c) (b.invert.poly c)) :
    property (IntermediateField.adjoin F (Set.range z)) := by
  obtain ⟨w,hw,he⟩ := total _ (a.holds_of_closed c one hone b hb z hz)
  rw [inverse_field_eq (b.eqs c) (b.invert.poly c) z hz, ← he,
    quotient_fields hc hp graph c one hone w hw source target sound]
  obtain ⟨p,_,hy⟩ := sound w hw
  exact true_chart p _ hy

end Q473Plus.Effect.Atlas
