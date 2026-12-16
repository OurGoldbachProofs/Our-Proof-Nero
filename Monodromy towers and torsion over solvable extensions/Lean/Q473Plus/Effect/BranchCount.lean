import Q473Plus.Effect.Branches
import Q473Plus.Effect.SyntaxCount

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {R : Type} {n : ℕ} {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

def Test.atlas (a : Test R (Fin n)) (one : R) (i : Fin (a.charts one).length) : Chart :=
  Formula.chart one ((a.charts one).get i).equations ((a.charts one).get i).invert

noncomputable def Basic.eqs (b : Basic R (Fin n)) (c : R → F) : Set (MvPolynomial (Fin n) F) :=
  Formula.poly c '' {p | p ∈ b.equations}

theorem Test.count {m d : ℕ} {Y Γ : Type*} [Finite Γ]
    (a : Test R (Fin n)) (c : R → F) (one : R) (hone : c one = 1)
    (x : Y → Fin n → Ω) (hinj : Function.Injective x)
    (hx : ∀ y, a.holds c (x y))
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (count : ∀ b ∈ a.charts one, ∀ σ, e * Nat.card Γ ≤ σ →
      Fintype.card (Option (Fin n)) ≤ σ →
      (∀ p ∈ inverseChart (b.eqs c) (b.invert.poly c), p.totalDegree ≤ σ) →
      (closedPoints (Ω := Ω) (b.eqs c) (b.invert.poly c)).encard ≤
        (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount (a.atlas one) m d := by
  have cover (y : Y) : ∃ i : Fin (a.charts one).length,
      ((a.charts one).get i).holds c (x y) := by
    obtain ⟨b,hb,h⟩ := (charts_spec c (x y) a one hone).mpr (hx y)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i,h⟩
  choose idx hidx using cover
  refine Formula.bound_by_syntax (fun _ : Fin (a.charts one).length => n) c one hone
    (fun i => ((a.charts one).get i).equations) (fun i => ((a.charts one).get i).invert)
    idx x ?_ (fun y => (hidx y).1) (fun y => (hidx y).2) e he ρ hρ ?_
  · intro u v h
    exact hinj (congrArg (fun t : Σ _ : Fin (a.charts one).length, Fin n → Ω => t.2) h)
  · intro i
    exact count _ (List.get_mem _ i)

theorem Test.holds_of_closed (a : Test R (Fin n)) (c : R → F) (one : R)
    (hone : c one = 1) (b : Basic R (Fin n)) (hb : b ∈ a.charts one)
    (z : Option (Fin n) → Ω) (hz : z ∈ closedPoints (b.eqs c) (b.invert.poly c)) :
    a.holds c (z ∘ some) := by
  obtain ⟨he,hu⟩ := (inverse_chart_spec (b.eqs c) (b.invert.poly c) z).mp hz
  refine (charts_spec c _ a one hone).mp ⟨b,hb,?_,?_⟩
  · intro p hp
    exact he _ ⟨p,hp,rfl⟩
  · intro h
    rw [h,zero_mul] at hu
    exact zero_ne_one hu

end Q473Plus.Effect.Atlas

