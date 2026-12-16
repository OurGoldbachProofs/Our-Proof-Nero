import Q484.Curve.GenericOrder

namespace Q484.Curve
open Module MvPolynomial
noncomputable section

variable {k : Type*} [Field k]

private def vanishing (U : Submodule k (PowerSeries k)) (n : ℕ) :
    Submodule k (PowerSeries k) where
  carrier := {u | u ∈ U ∧ ∀ i < n, PowerSeries.coeff i u = 0}
  zero_mem' := ⟨U.zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨U.add_mem ha.1 hb.1, fun i hi => by rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨U.smul_mem c ha.1, fun i hi => by rw [map_smul, ha.2 i hi, smul_zero]⟩

private theorem maximal_jet (U : Submodule k (PowerSeries k)) [FiniteDimensional k U]
    (hne : U ≠ ⊥) :
    ∃ n : ℕ, ∃ u ∈ vanishing U n, u ≠ 0 ∧ vanishing U (n+1) = ⊥ := by
  classical
  have le (n : ℕ) : vanishing U n ≤ U := fun _ h => h.1
  have mono {n m : ℕ} (h : n ≤ m) : vanishing U m ≤ vanishing U n :=
    fun _ hx => ⟨hx.1, fun i hi => hx.2 i (hi.trans_le h)⟩
  haveI (n : ℕ) : FiniteDimensional k (vanishing U n) :=
    FiniteDimensional.of_injective (Submodule.inclusion (le n)) (Submodule.inclusion_injective _)
  have ex : ∃ d : ℕ, ∃ n, vanishing U n ≠ ⊥ ∧ finrank k (vanishing U n) = d := by
    have h : vanishing U 0 = U := le_antisymm (le 0) (fun _ hx => ⟨hx, by simp⟩)
    exact ⟨_, 0, by rw [h]; exact hne, rfl⟩
  obtain ⟨n,hn,hd⟩ := Nat.find_spec ex
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have nz : ∃ i, PowerSeries.coeff i u ≠ 0 := by
    by_contra! hh
    apply hu0
    ext i
    rw [hh, map_zero]
  let m := Nat.find nz
  have hmn : n ≤ m := le_of_not_gt fun h => Nat.find_spec nz (hu.2 m h)
  refine ⟨m, u, ⟨hu.1, fun i hi => Classical.byContradiction fun h => Nat.find_min nz hi h⟩, hu0, ?_⟩
  by_contra h
  have hmin := Nat.find_min' ex
    (show ∃ j, vanishing U j ≠ ⊥ ∧ finrank k (vanishing U j) =
        finrank k (vanishing U (m+1)) from ⟨_, h, rfl⟩)
  have sub := mono (show n ≤ m+1 by omega)
  have eq := Submodule.eq_of_le_of_finrank_eq sub
    (le_antisymm (Submodule.finrank_mono sub) (hd.le.trans hmin))
  have hm : u ∈ vanishing U (m+1) := eq.symm ▸ hu
  exact Nat.find_spec nz (hm.2 m (Nat.lt_succ_self _))

/-- Expansions at a point outside the divisor. Multiplication sends
H⁰(K-D) × H⁰(D) into H⁰(K). The last identity is Riemann–Roch for D. -/
theorem clifford_of_expansions (U F G : Submodule k (PowerSeries k))
    [FiniteDimensional k U] [FiniteDimensional k F] [FiniteDimensional k G]
    (hne : U ≠ ⊥) (inc : U ≤ G) (mul : ∀ u ∈ U, ∀ f ∈ F, u*f ∈ G)
    (d : ℕ) (rr : finrank k F + finrank k G = d + 1 + finrank k U) :
    2 * finrank k U + d ≤ 2 * finrank k G := by
  obtain ⟨n,u,hu,hne',hmax⟩ := maximal_jet U hne
  let T : (U × F) →ₗ[k] (G × k) := {
    toFun := fun z => (⟨z.1.val + u*z.2.val, G.add_mem (inc z.1.property)
      (mul u hu.1 _ z.2.property)⟩, PowerSeries.coeff 0 z.2.val)
    map_add' := by
      intro x y
      apply Prod.ext
      · apply Subtype.ext
        simp [mul_add, add_add_add_comm]
      · simp
    map_smul' := by
      intro a x
      apply Prod.ext
      · apply Subtype.ext
        simp [smul_add]
      · simp }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨a,f⟩ h
    have h1 : a.val + u*f.val = 0 := congrArg (fun z : G × k => z.1.val) h
    have h2 : PowerSeries.coeff 0 f.val = 0 := congrArg Prod.snd h
    have hm : u*f.val ∈ vanishing U (n+1) := by
      refine ⟨?_, ?_⟩
      · rw [eq_neg_of_add_eq_zero_right h1]
        exact U.neg_mem a.property
      intro i hi
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have he : p.1 + p.2 = i := by simpa using hp
      by_cases hb : p.2 = 0
      · rw [hb, h2, mul_zero]
      · rw [hu.2 p.1 (by omega), zero_mul]
    rw [hmax] at hm
    have hz : u*f.val = 0 := hm
    have hf := (mul_eq_zero.mp hz).resolve_left hne'
    rw [hz, add_zero] at h1
    exact Prod.ext (Subtype.ext h1) (Subtype.ext hf)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
  omega

variable {K σ ρ ι : Type*} [CharZero k] [Field K] [Algebra k K]
  [Fintype ρ] [Fintype ι]

/-- §12.3. The multiplicity is the common order of the pulled-back linear
system. Its dimension and the Clifford estimate are conclusions. -/
theorem orders_of_section_expansions {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (points support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (U F G : Submodule k (PowerSeries k))
    [FiniteDimensional k U] [FiniteDimensional k F] [FiniteDimensional k G]
    (proper : finrank k V < finrank k (ρ → k))
    (inc : U ≤ G) (mul : ∀ u ∈ U, ∀ f ∈ F, u*f ∈ G)
    (rr : finrank k F + finrank k G = (∑ x ∈ support, multiplicity x) + 1 + finrank k U)
    (pull : Module.Dual k ((ρ → k) ⧸ V) →ₗ[k] U) (inj : Function.Injective pull)
    (jet : X → U →ₗ[k] PowerSeries k)
    (deriv : ∀ x ∈ points, ∀ l n, PowerSeries.coeff n (jet x (pull l)) =
      l (V.mkQ (differentialCoeffs (c x) n)))
    (vanish : ∀ x ∈ points, ∀ i < multiplicity x, ∀ l,
      PowerSeries.coeff i (jet x (pull l)) = 0)
    (attain : ∀ x ∈ points, ∃ l, PowerSeries.coeff (multiplicity x) (jet x (pull l)) ≠ 0) :
    (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
      (fun n i => algebraMap k K (c x n i))) (multiplicity x + 1)) ∧
    (∑ x ∈ points, ((multiplicity x + 1) - 1)) ≤
      2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
    (finrank k G = finrank k (ρ → k) → V = ⊥ → ∀ x ∈ points,
      ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) 1) := by
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have dual := (Module.finBasis k ((ρ → k) ⧸ V)).toDualEquiv.finrank_eq
  have q := V.finrank_quotient_add_finrank
  have bound : finrank k (ρ → k) - finrank k V ≤ finrank k U := by omega
  have hne : U ≠ ⊥ := by
    intro hz
    have h0 : finrank k U = 0 := by rw [hz]; simp
    omega
  refine generic_ideal_orders M ht V fixedSpace points support c multiplicity constant
    ?_ outside _ _ bound (clifford_of_expansions U F G hne inc mul _ rr)
  intro x hx
  constructor
  · intro i hi l hl
    have h := vanish x hx i hi (V.liftQ l hl)
    rw [deriv x hx] at h
    exact h
  · obtain ⟨l,hl⟩ := attain x hx
    rw [deriv x hx] at hl
    refine ⟨l.comp V.mkQ, ?_, hl⟩
    intro y hy
    change l (V.mkQ y) = 0
    rw [show V.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hy, map_zero]

end
end Q484.Curve
