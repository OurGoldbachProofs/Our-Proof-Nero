import Q473Plus.Effect.Graph

namespace Q473Plus.Effect.Atlas

/-- A quotient code need not be computed by a function. Different
witnesses for the presentation of a fixed moduli point are allowed. -/
def Separates {P X : Type*} (equiv : P → P → Prop) (graph : P → X → Prop) : Prop :=
  ∀ p q x y, graph p x → graph q y → (x = y ↔ equiv p q)

theorem same_quotient {P X Y : Type*} {equiv : P → P → Prop}
    {codes : P → X → Prop} {points : P → Y → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    {x x' : X} {y y' : Y}
    (h : ∃ p, codes p x ∧ points p y)
    (h' : ∃ q, codes q x' ∧ points q y') :
    x = x' ↔ y = y' := by
  obtain ⟨p,px,py⟩ := h
  obtain ⟨q,qx,qy⟩ := h'
  exact (hc p q x x' px qx).trans (hp p q y y' py qy).symm

open MvPolynomial

theorem quotient_fields_eq {k Ω ι α β P : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] [CharZero k] [Finite ι]
    {equiv : P → P → Prop}
    {codes : P → (α → Ω) → Prop} {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (eqs : Set (MvPolynomial ι k)) (w : ι → Ω)
    (hw : ∀ p ∈ eqs, aeval w p = 0) (source : α → ι) (target : β → ι)
    (sound : ∀ z : ι → Ω, (∀ p ∈ eqs, aeval z p = 0) →
      ∃ p, codes p (z ∘ source) ∧ points p (z ∘ target)) :
    IntermediateField.adjoin k (Set.range (w ∘ source)) =
      IntermediateField.adjoin k (Set.range (w ∘ target)) :=
  graph_fields_eq eqs w hw source target
    (fun z hz => same_quotient hc hp (sound z hz) (sound w hw))

/-- Inverse coordinates for a basic locally closed condition are unique.
Thus adjoining them preserves the separation test. -/
theorem separates_inverse {P α Ω : Type*} [Field Ω] {equiv : P → P → Prop}
    {codes : P → (α → Ω) → Prop}
    (hc : Separates equiv codes) (f : (α → Ω) → Ω) :
    Separates equiv (fun p (x : (α → Ω) × Ω) => codes p x.1 ∧ f x.1 * x.2 = 1) := by
  rintro p q ⟨x,u⟩ ⟨y,v⟩ ⟨hx,hu⟩ ⟨hy,hv⟩
  change f x * u = 1 at hu
  change f y * v = 1 at hv
  rw [← hc p q x y hx hy]
  constructor
  · exact fun h => congrArg Prod.fst h
  · rintro rfl
    have hn : f x ≠ 0 := by intro h; rw [h,zero_mul] at hu; exact zero_ne_one hu
    exact Prod.ext rfl (mul_left_cancel₀ hn (hu.trans hv.symm))

end Q473Plus.Effect.Atlas
