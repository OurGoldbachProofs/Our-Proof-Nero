import Q473Plus.Effect.InverseChart
import Q473Plus.Effect.ChartCount
import Q473Plus.Effect.QuotientGraph

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

def closedPoints {ι : Type*} (eqs : Set (MvPolynomial ι F)) (f : MvPolynomial ι F) :
    Set (Option ι → Ω) := {z | ∀ p ∈ inverseChart eqs f, aeval z p = 0}

theorem level_points_of_basic_charts {k m d : ℕ} (charts : Fin k → Chart)
    {Y Γ : Type*} [Finite Γ] {ι : Fin k → Type*}
    (eqs : ∀ i, Set (MvPolynomial (ι i) F)) (f : ∀ i, MvPolynomial (ι i) F)
    (idx : Y → Fin k) (x : ∀ y, ι (idx y) → Ω)
    (separate : Function.Injective (fun y => (⟨idx y, x y⟩ : Σ i, ι i → Ω)))
    (hx : ∀ y, ∀ p ∈ eqs (idx y), aeval (x y) p = 0)
    (hf : ∀ y, aeval (x y) (f (idx y)) ≠ 0)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (count : ∀ i σ, e * Nat.card Γ ≤ σ → (charts i).ambient ≤ σ →
      (charts i).degree ≤ σ → (closedPoints (Ω := Ω) (eqs i) (f i)).encard ≤
        (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount charts m d := by
  choose z hz using fun y =>
    (exists_inverse_chart (eqs (idx y)) (f (idx y)) (x y) (hx y) (hf y)).exists
  let pts := fun i => closedPoints (Ω := Ω) (eqs i) (f i)
  let code : Y → Σ i, pts i := fun y => ⟨idx y, z y, (hz y).2⟩
  refine level_points charts m d pts code ?_ e he ρ hρ count
  let forget : (Σ i, pts i) → Σ i, ι i → Ω :=
    fun t => ⟨t.1, t.2.val ∘ some⟩
  have h (y : Y) : forget (code y) = ⟨idx y, x y⟩ := by
    change (⟨idx y, z y ∘ some⟩ : Σ i, ι i → Ω) = _
    rw [(hz y).1]
  intro a b hab
  exact separate ((h a).symm.trans ((congrArg forget hab).trans (h b)))



theorem inverse_field_eq [IsAlgClosed Ω] [CharZero F] {ι : Type*} [Finite ι]
    (eqs : Set (MvPolynomial ι F)) (f : MvPolynomial ι F)
    (z : Option ι → Ω) (hz : z ∈ closedPoints eqs f) :
    IntermediateField.adjoin F (Set.range z) =
      IntermediateField.adjoin F (Set.range (z ∘ some)) := by
  change ∀ p ∈ inverseChart eqs f, aeval z p = 0 at hz
  obtain ⟨hx, hu⟩ := (inverse_chart_spec eqs f z).mp hz
  have hf : aeval (z ∘ some) f ≠ 0 := by
    intro h
    rw [h, zero_mul] at hu
    exact zero_ne_one hu
  have h := exists_inverse_chart eqs f (z ∘ some) hx hf
  apply graph_fields_eq (inverseChart eqs f) z hz id some
  intro y hy
  change y = z ↔ y ∘ some = z ∘ some
  constructor
  · rintro rfl
    rfl
  · intro he
    exact h.unique ⟨he,hy⟩ ⟨rfl,hz⟩



/-- Transfer a property of the generated field (in particular general type)
from the true moduli point to the closed inverse chart. -/
theorem transfer_to_closed_chart [IsAlgClosed Ω] [CharZero F]
    {ι β τ P : Type*} [Finite ι] [Finite τ]
    (eqs : Set (MvPolynomial ι F)) (f : MvPolynomial ι F)
    (z : Option ι → Ω) (hz : z ∈ closedPoints eqs f)
    {equiv : P → P → Prop} {codes : P → (ι → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (branch : Set (MvPolynomial τ F)) (w : τ → Ω)
    (hw : ∀ p ∈ branch, aeval w p = 0) (source : ι → τ) (target : β → τ)
    (matchCode : w ∘ source = z ∘ some)
    (sound : ∀ v : τ → Ω, (∀ p ∈ branch, aeval v p = 0) →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (property : IntermediateField F Ω → Prop)
    (true_chart : ∀ p y, points p y → property (IntermediateField.adjoin F (Set.range y))) :
    property (IntermediateField.adjoin F (Set.range z)) := by
  rw [inverse_field_eq eqs f z hz, ← matchCode,
    quotient_fields_eq hc hp branch w hw source target sound]
  obtain ⟨p, _, hy⟩ := sound w hw
  exact true_chart p _ hy

end Q473Plus.Effect.Atlas
