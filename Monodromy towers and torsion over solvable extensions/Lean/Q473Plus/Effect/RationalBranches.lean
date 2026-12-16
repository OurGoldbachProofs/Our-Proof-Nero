import Q473Plus.Effect.BranchCount

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {R : Type} {n : ℕ} {k : Type*} [Field k]

/-- Keep only coordinates in the given set, including the inverse coordinate.
The ambient algebraically closed field is used for the equations only. -/
theorem Test.count_restricted {m d : ℕ} {Y Γ : Type*} [Finite Γ]
    (a : Test R (Fin n)) (c : R → k) (one : R) (hone : c one = 1)
    (K : Set k) (x : Y → Fin n → k) (hinj : Function.Injective x)
    (hx : ∀ y, a.holds c (x y)) (hK : ∀ y i, x y i ∈ K)
    (hinv : ∀ b ∈ a.charts one, ∀ y, aeval (x y) (b.invert.poly c) ≠ 0 →
      (aeval (x y) (b.invert.poly c))⁻¹ ∈ K)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (count : ∀ b ∈ a.charts one, ∀ σ, e * Nat.card Γ ≤ σ →
      Fintype.card (Option (Fin n)) ≤ σ →
      (∀ p ∈ inverseChart (b.eqs c) (b.invert.poly c), p.totalDegree ≤ σ) →
      {z ∈ closedPoints (Ω := k) (b.eqs c) (b.invert.poly c) | ∀ i, z i ∈ K}.encard ≤
        (ack 23 (σ+1) : ℕ)) :
    Finite Y ∧ Nat.card Y ≤ atlasCount (a.atlas one) m d := by
  let branch := (a.charts one).get
  have cover (y : Y) : ∃ i, (branch i).holds c (x y) := by
    obtain ⟨b,hb,h⟩ := (charts_spec c (x y) a one hone).mpr (hx y)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i,h⟩
  choose idx hidx using cover
  let pts := fun i => {z ∈ closedPoints (Ω := k) ((branch i).eqs c)
    ((branch i).invert.poly c) | ∀ j, z j ∈ K}
  let lift : Y → Option (Fin n) → k := fun y j =>
    Option.elim j (aeval (x y) ((branch (idx y)).invert.poly c))⁻¹ (x y)
  have mem (y : Y) : lift y ∈ pts (idx y) := by
    have hz : lift y ∘ some = x y := rfl
    refine ⟨(inverse_chart_spec _ _ _).mpr ?_, ?_⟩
    · rw [hz]
      constructor
      · rintro _ ⟨p,hp,rfl⟩
        exact (hidx y).1 p hp
      · exact mul_inv_cancel₀ (hidx y).2
    · intro j
      cases j with
      | none => exact hinv _ (List.get_mem _ (idx y)) y (hidx y).2
      | some j => exact hK y j
  let encode : Y → Σ i, pts i := fun y => ⟨idx y, lift y, mem y⟩
  refine level_points (a.atlas one) m d pts encode ?_ e he ρ hρ ?_
  · intro y z h
    exact hinj (congrArg (fun t : Σ i, pts i => t.2.val ∘ some) h)
  · intro i σ hσ hdim hdeg
    apply count (branch i) (List.get_mem _ i) σ hσ
    · simpa [atlas, Formula.chart] using hdim
    · intro p hp
      exact (Formula.chart_degree c one hone (branch i).equations (branch i).invert p hp).trans hdeg



/-- For subfields the extra inverse-coordinate test follows from the
coefficient and code inclusions. -/
theorem Formula.eval_mem (K : Subfield k) (c : R → k) (hc : ∀ r, c r ∈ K)
    (x : Fin n → k) (hx : ∀ i, x i ∈ K) (p : Formula R (Fin n)) :
    aeval x (p.poly c) ∈ K := by
  induction p with
  | coeff r => simpa [poly] using hc r
  | var i => simpa [poly] using hx i
  | sub a b ha hb => rw [poly, map_sub]; exact K.sub_mem ha hb
  | add a b ha hb => rw [poly, map_add]; exact K.add_mem ha hb
  | mul a b ha hb => rw [poly, map_mul]; exact K.mul_mem ha hb

theorem Test.inverse_mem_subfield {Y : Type*} (a : Test R (Fin n))
    (K : Subfield k) (c : R → k) (hc : ∀ r, c r ∈ K) (one : R)
    (x : Y → Fin n → k) (hx : ∀ y i, x y i ∈ K) :
    ∀ b ∈ a.charts one, ∀ y, aeval (x y) (b.invert.poly c) ≠ 0 →
      (aeval (x y) (b.invert.poly c))⁻¹ ∈ K := by
  intro b _ y _
  exact K.inv_mem (Formula.eval_mem K c hc (x y) (hx y) b.invert)

end Q473Plus.Effect.Atlas
