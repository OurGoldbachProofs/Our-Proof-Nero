import Q473Plus.Surface.FixedFour
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter
variable {p : ℕ} [Fact p.Prime]

def periodOfError (p r s : ℕ) (count : ℕ → ℕ) : Prop :=
  ∃ b, ∀ h ≥ b, (Nat.log p (count (h+s)) : ℤ) - (4:ℤ)*r*2^(h+s) =
    (Nat.log p (count h) : ℤ) - (4:ℤ)*r*2^h

theorem period_of_counts (hp : 5 ≤ p) {r L : ℕ} (hr : 7*L ≤ 4*r)
    (count : ℕ → ℕ)
    (hc : ∀ h : ℕ, 0 < h → count h = p^(4*r*2^h-7*L+1+correction p L h)) (s : ℕ) :
    periodOfError p r s count ↔ orderOf (2 : ZMod (p^(L-1))) ∣ s := by
  have eq (h : ℕ) (hh : 0 < h) :
      (Nat.log p (count h) : ℤ) - (4:ℤ)*r*2^h = 1 - (7:ℤ)*L + correction p L h := by
    have le := hr.trans (Nat.le_mul_of_pos_right (4*r) (show 0 < 2^h by positivity))
    rw [hc h hh,Nat.log_pow (by omega : 1 < p),Nat.cast_add,Nat.cast_add,Nat.cast_sub le]
    push_cast
    ring
  rw [← correction_period_iff hp]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+1,fun h hh => ?_⟩
    have e := hb h (by omega)
    rw [eq _ (by omega),eq _ (by omega)] at e
    omega
  · rintro ⟨b,hb⟩
    refine ⟨b+1,fun h hh => ?_⟩
    rw [eq _ (by omega),eq _ (by omega),hb h (by omega)]

theorem surface_actual_period {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[p])
    (op : IsOpen {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h)) ∧
      ∀ s, periodOfError p r s (fun h => Nat.card (PrimaryTower B.variety p h)) ↔
        orderOf (2 : ZMod (p^(L-1))) ∣ s := by
  filter_upwards [surface_actual C _ (standardFour_dual p) sub op analytic
    (surface_from_free_lie ref) hp L hL,eventually_ge_atTop (7*L)] with r h hr
  obtain ⟨E,fin,inst,B,hc⟩ := h
  exact ⟨E,fin,inst,B,hc,period_of_counts hp (by omega) _ hc⟩
end Q473Plus.Surface
