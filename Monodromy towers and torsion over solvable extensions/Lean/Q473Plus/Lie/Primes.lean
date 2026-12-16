import Q473.PrimeBridge.Main

/-! Section 7. Explicit stabiliser index and the level-one obstruction.
The coordinate argument follows Q473.PrimeBridge.uniform_prime_bound.
We retain the field and the rank-one witness for use with the trace test. -/
namespace Q473Plus.Lie.Primes

open Q473.Rank Q473.Limit Q473.GroupTheory Q473.PrimeBridge

theorem solvableLineBound_eq (n : ℕ) :
    solvableLineBound n = n ^ 2 * (n ^ 2).factorial := by
  induction n with
  | zero => simp [solvableLineBound]
  | succ n ih =>
    rw [solvableLineBound, ih]
    apply max_eq_left
    have hn : n + 1 ≤ n ^ 2 + 1 := by
      cases n <;> nlinarith
    have hs : n ^ 2 + 1 ≤ (n + 1) ^ 2 := by nlinarith
    calc
      (n + 1) * (n ^ 2 * (n ^ 2).factorial)
          = n ^ 2 * ((n + 1) * (n ^ 2).factorial) := by ring
      _ ≤ n ^ 2 * (n ^ 2 + 1).factorial := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
      _ ≤ (n + 1) ^ 2 * ((n + 1) ^ 2).factorial :=
        Nat.mul_le_mul (by omega) (Nat.factorial_le hs)
    exact le_rfl

theorem trace_factor_ne_zero {p m : ℕ} (L : Type) [Field L] [CharP L p]
    (hm : 2 ≤ m) (hp : m + 1 < p) : (m : L) ^ 2 - 1 ≠ 0 := by
  have hcast : ∀ a : ℕ, 0 < a → a < p → (a : L) ≠ 0 := by
    intro a ha hap hz
    exact (not_le.mpr hap) (Nat.le_of_dvd ha ((CharP.cast_eq_zero_iff L p a).mp hz))
  have hneg : (m : L) - 1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ m by omega)] using
      hcast (m - 1) (by omega) (by omega)
  have hpos : (m : L) + 1 ≠ 0 := by
    simpa using hcast (m + 1) (by omega) hp
  rw [show (m : L) ^ 2 - 1 = ((m : L) - 1) * ((m : L) + 1) by ring]
  exact mul_ne_zero hneg hpos

theorem trace_product_ne_zero {p g : ℕ} (L : Type) [Field L] [CharP L p]
    (hp : 2 * g + 1 < p) :
    (∏ m ∈ Finset.Icc 2 (2 * g), ((m : L) ^ 2 - 1)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro m hm
  obtain ⟨hm, hm'⟩ := Finset.mem_Icc.mp hm
  exact trace_factor_ne_zero L hm (by omega)

variable {g : ℕ} {T : Type} {S : T → Type} [∀ t, Fintype (S t)]
  {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

theorem rankOne_of_large_prime
    (A : ∀ t, S t → Matrix (Fin (2*g)) (Fin (2*g)) ℤ)
    {C : ℕ} (hlarge : C < p)
    (ρ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)) (hq : StableQuotients A C ρ)
    (x : Fin (2*g) → ZMod p) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ u ∈ Subgroup.derivedSeries G h, (ρ u).mulVec x = x) :
    ∃ (t : T) (L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)))
      (y : S t → L), hasRankOne (linComb (A t) y) := by
  have hp : Fact p.Prime := inferInstance
  have : Nonempty (Fin (2*g)) := by
    by_contra hn
    exact hx (funext fun i => (hn ⟨i⟩).elim)
  obtain ⟨H, hH, L, r, hr, β, v, W, hv, hs, hl⟩ :=
    stable_power_of_derived_fix ρ x hx h hfix _ le_rfl
  obtain ⟨t, ρ', P, Q, hQP, hi, hd⟩ := hq H hH
  obtain ⟨W', hv', hs', hl'⟩ := transport_stable_power H ρ ρ' P Q hQP hi β v W hv hs hl
  obtain ⟨q, q', α, a, c, hleft, hright, hc, hbound, hk, hm⟩ := hd r hr W' hs'
  let D := Fin r × Fin (2*g)
  let π := modCoords p D
  have hcancel : Function.Injective (fun x : D → ℤ_[p] => (p ^ 1) • x) := by
    intro x y hxy
    funext i
    have he : (p ^ 1) • x i = (p ^ 1) • y i := congrFun hxy i
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hp.out.ne_zero)) he
  refine ⟨t, L, ?_⟩
  refine quotient_line_forces_rankOne (ℓ := p) (n := 1) (a := a)
    q q' α hp.out.one_lt hcancel hleft hright hc hbound hlarge (A t) β
    (fun i j a b => linComb (A t) (fun s => PadicInt.toZMod (c i j s)) a b)
    (fun i j => ⟨fun s => PadicInt.toZMod (c i j s), fun _ _ => rfl⟩)
    π (modCoords_surjective p D) (combineBlocks β ∘ π) ?_ _ hv' ?_
  · intro z
    obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective z
    unfold π
    rw [Function.comp_apply, torsionReduction_mk, LinearMap.comp_apply, ← hm,
      modCoords_mk, modCoords_mk]
    exact reduce_integral_action (A t) c β y
  · rw [Set.image_comp, ← hl']
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective u
      unfold π
      rw [modCoords_mk]
      exact (hk y).mp hu
    · intro hz
      obtain ⟨u, rfl⟩ := modCoords_surjective p D z
      refine ⟨u, ?_, rfl⟩
      obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective u
      rw [modCoords_mk] at hz
      exact (hk y).mpr hz

theorem explicit_prime_bound
    (A : ∀ t, S t → Matrix (Fin (2*g)) (Fin (2*g)) ℤ)
    {C D : ℕ}
    (ρ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)) (hq : StableQuotients A C ρ)
    (x : Fin (2*g) → ZMod p) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ u ∈ Subgroup.derivedSeries G h, (ρ u).mulVec x = x)
    (hexclude : D < p → ∀ (t : T) (L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p))),
      (∏ m ∈ Finset.Icc 2 (2 * g), ((m : L) ^ 2 - 1)) ≠ 0 →
      ∀ y : S t → L, ¬ hasRankOne (linComb (A t) y)) :
    p ≤ max C (max D (2 * g + 1)) := by
  by_contra! hlarge
  obtain ⟨hC, hD⟩ := max_lt_iff.mp hlarge
  obtain ⟨hD, hg⟩ := max_lt_iff.mp hD
  obtain ⟨t, L, y, hy⟩ := rankOne_of_large_prime A hC ρ hq x hx h hfix
  exact hexclude hD t L (trace_product_ne_zero L hg) y hy

end Q473Plus.Lie.Primes
