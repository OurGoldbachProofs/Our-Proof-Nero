import Mathlib

namespace Q484.Curve

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- At every lower degree all the integrals vanish, and at this
degree one of them has a nonzero coefficient. -/
def HasAnnihilatorOrder (V : Submodule K E) (c : ℕ → E) (n : ℕ) : Prop :=
  (∀ i < n, ∀ l : E →ₗ[K] K, V ≤ LinearMap.ker l → l (c i) = 0) ∧
  ∃ l : E →ₗ[K] K, V ≤ LinearMap.ker l ∧ l (c n) ≠ 0

theorem detected_by_annihilators (V : Submodule K E) (x : E) :
    (∀ l : E →ₗ[K] K, V ≤ LinearMap.ker l → l x = 0) ↔ x ∈ V := by
  classical
  constructor
  · intro h
    let b := Module.Free.chooseBasis K (E ⧸ V)
    have hz : V.mkQ x = 0 := by
      apply b.repr.injective
      rw [map_zero]
      apply Finsupp.ext
      intro i
      change b.coord i (V.mkQ x) = 0
      apply h ((b.coord i).comp V.mkQ)
      intro y hy
      change b.coord i (V.mkQ y) = 0
      rw [show V.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hy, map_zero]
    exact (Submodule.Quotient.mk_eq_zero V).mp hz
  · intro hx l hl
    exact hl hx

theorem annihilator_order_iff (V : Submodule K E) (c : ℕ → E) (n : ℕ) :
    HasAnnihilatorOrder V c n ↔ (∀ i < n, c i ∈ V) ∧ c n ∉ V := by
  classical
  unfold HasAnnihilatorOrder
  simp only [detected_by_annihilators]
  apply and_congr_right
  intro _
  rw [← detected_by_annihilators V (c n)]
  simp only [not_forall, exists_prop]

def differentialCoeffs (c : ℕ → E) (i : ℕ) : E :=
  (i + 1) • c (i + 1)

theorem differential_mem_iff [CharZero K] (V : Submodule K E) (c : ℕ → E) (i : ℕ) :
    differentialCoeffs c i ∈ V ↔ c (i + 1) ∈ V := by
  unfold differentialCoeffs
  rw [← Nat.cast_smul_eq_nsmul K]
  constructor
  · intro h
    have hn : ((i + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    simpa only [inv_smul_smul₀ hn] using V.smul_mem (((i + 1 : ℕ) : K)⁻¹) h
  · exact V.smul_mem _

/-- §12, lines 4331–4339. The input on coefficients is the algebraic
vector comparison from finite rank. The hypothesis on the derivative
is the common vanishing order of the pulled-back differentials. -/
theorem integral_order_of_differential [CharZero K]
    {L F : Type*} [Field L] [AddCommGroup F] [Module L F]
    (V : Submodule K E) (W : Submodule L F) (c : ℕ → E) (a : ℕ → F)
    (hzero : a 0 = 0) (hcompare : ∀ i, a i ∈ W ↔ c i ∈ V)
    {n : ℕ} (hd : HasAnnihilatorOrder V (differentialCoeffs c) n) :
    HasAnnihilatorOrder W a (n + 1) := by
  rw [annihilator_order_iff] at hd ⊢
  constructor
  · intro i hi
    cases i with
    | zero => rw [hzero]; exact W.zero_mem
    | succ j =>
      exact (hcompare _).mpr ((differential_mem_iff V c j).mp
        (hd.1 j (Nat.lt_of_succ_lt_succ hi)))
  · intro h
    exact hd.2 ((differential_mem_iff V c n).mpr ((hcompare _).mp h))

/-- §12, lines 4340–4342. Clifford's inequality in doubled form for
K_C-D reads 2 h⁰(K_C-D) + deg D ≤ 2 genus. The finite set here may be
any subset of the support used to compute the effective divisor's degree. -/
theorem total_order_excess {X : Type*} (points support : Finset X)
    (hsub : points ⊆ support) (ord multiplicity : X → ℕ)
    (hord : ∀ x ∈ points, ord x = multiplicity x + 1)
    (genus g dimV sections : ℕ) (hsections : g - dimV ≤ sections)
    (hClifford : 2 * sections + ∑ x ∈ support, multiplicity x ≤ 2 * genus) :
    ∑ x ∈ points, (ord x - 1) ≤ 2 * genus - 2 * (g - dimV) := by
  calc
    _ = ∑ x ∈ points, multiplicity x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hord x hx, Nat.add_sub_cancel]
    _ ≤ ∑ x ∈ support, multiplicity x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
    _ ≤ _ := by omega

/-- The ideal of power series with no terms below degree n. -/
def vanishingSeries (K : Type*) [Field K] (n : ℕ) : Ideal (PowerSeries K) where
  carrier := {f | ∀ i < n, PowerSeries.coeff i f = 0}
  zero_mem' := by intro i _; exact map_zero _
  add_mem' := by
    intro f g hf hg i hi
    rw [map_add, hf i hi, hg i hi, add_zero]
  smul_mem' := by
    intro f g hg i hi
    change PowerSeries.coeff i (f * g) = 0
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he : p.1 + p.2 = i := by simpa using hp
    rw [hg p.2 (by omega), mul_zero]

/-- The formal ideal of the annihilating integrals, in the local parameter. -/
noncomputable def annihilatorIdeal (V : Submodule K E) (c : ℕ → E) : Ideal (PowerSeries K) :=
  Ideal.span {f | ∃ l : E →ₗ[K] K, V ≤ LinearMap.ker l ∧
    ∀ i, PowerSeries.coeff i f = l (c i)}

theorem annihilator_ideal_order {V : Submodule K E} {c : ℕ → E} {n : ℕ}
    (h : HasAnnihilatorOrder V c n) :
    annihilatorIdeal V c ≤ vanishingSeries K n ∧
    ¬ annihilatorIdeal V c ≤ vanishingSeries K (n + 1) := by
  constructor
  · apply Ideal.span_le.mpr
    rintro f ⟨l, hl, hf⟩ i hi
    rw [hf i, h.1 i hi l hl]
  · intro hle
    obtain ⟨l, hl, hn⟩ := h.2
    have hmem : PowerSeries.mk (fun i => l (c i)) ∈ annihilatorIdeal V c := by
      apply Ideal.subset_span
      exact ⟨l, hl, fun i => by rw [PowerSeries.coeff_mk]⟩
    have hz := hle hmem n (Nat.lt_succ_self n)
    rw [PowerSeries.coeff_mk] at hz
    exact hn hz

end Q484.Curve
