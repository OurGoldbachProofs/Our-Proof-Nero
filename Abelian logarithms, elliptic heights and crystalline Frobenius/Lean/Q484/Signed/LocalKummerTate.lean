import Q484.Signed.Restriction

namespace Q484.Signed
open scoped TensorProduct
noncomputable section

def kummerPrimary (p : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have h : p ^ (n + m) • x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
    rw [smul_add, h, zero_add, pow_add, mul_smul, hm, smul_zero]

variable (p : ℕ) [Fact p.Prime]
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

def kummerFraction (n : ℕ) : kummerPrimary p :=
  ⟨((1 / (p ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ)), n, by
    have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
    have he := addOrderOf_nsmul_eq_zero ((1 / (p ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ))
    rw [AddCircle.addOrderOf_period_div hp] at he
    exact he⟩

theorem kummerFraction_order (n : ℕ) : addOrderOf (kummerFraction p n) = p ^ n := by
  rw [← AddSubgroup.addOrderOf_coe]
  exact AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (pow_pos (Fact.out : p.Prime).pos _)

theorem kummerFraction_succ (n : ℕ) :
    p • kummerFraction p (n + 1) = kummerFraction p n := by
  apply Subtype.ext
  change p • ((1 / (p ^ (n+1) : ℕ) : ℚ) : AddCircle (1 : ℚ)) = ↑(1 / (p ^ n : ℕ) : ℚ)
  rw [← AddCircle.coe_nsmul]
  congr 1
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, pow_succ]
  field_simp

theorem kummerFraction_level (n : ℕ) (x : AddCircle (1 : ℚ)) (hx : p ^ n • x = 0) :
    ∃ m : ℕ, x = m • (kummerFraction p n).val := by
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico x
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  have hm0 : 0 ≤ m := by
    have h : (0 : ℚ) ≤ m := hm.symm ▸ mul_nonneg (Nat.cast_nonneg _) hr.1
    exact_mod_cast h
  refine ⟨m.toNat, ?_⟩
  change (r : AddCircle (1 : ℚ)) = m.toNat • ((1 / (p ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ))
  rw [← AddCircle.coe_nsmul]
  congr 1
  have hn : (↑(p ^ n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  rw [nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hm0, hm]
  field_simp

theorem kummerFraction_surj (x : kummerPrimary p) :
    ∃ n m : ℕ, x = m • kummerFraction p n := by
  obtain ⟨n, hn⟩ := x.property
  obtain ⟨m, hm⟩ := kummerFraction_level p n x.val hn
  exact ⟨n, m, Subtype.ext hm⟩

theorem kummerTensorFraction {L : Type*} [AddCommGroup L] (u : L ⊗[ℤ] kummerPrimary p) :
    ∃ (x : L) (n : ℕ), u = x ⊗ₜ[ℤ] kummerFraction p n := by
  have raise (x : L) (n m : ℕ) :
      x ⊗ₜ[ℤ] kummerFraction p n = (p ^ m • x) ⊗ₜ[ℤ] kummerFraction p (n + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, pow_succ', mul_smul, Nat.add_succ, TensorProduct.smul_tmul p (p ^ m • x),
        kummerFraction_succ]
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul x a =>
    obtain ⟨n, m, rfl⟩ := kummerFraction_surj p a
    exact ⟨m • x, n, by rw [TensorProduct.smul_tmul]⟩
  | add u v hu hv =>
    obtain ⟨x, n, rfl⟩ := hu
    obtain ⟨y, m, rfl⟩ := hv
    exact ⟨p ^ m • x + p ^ n • y, n + m,
      by rw [raise x n m, raise y m n, Nat.add_comm m n, TensorProduct.add_tmul]⟩

/-- Local Tate adjunction at a finite layer and the Kummer description
of the base local condition give a common denominator for all pairings. -/
theorem localKummerTate {G M J L H T : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup L] [AddCommGroup H] [AddCommGroup T]
    (N : Subgroup G) (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (integral : J → L →+ ℤ_[p]) (eval : ℕ → ℤ_[p] →+ AddCircle (1 : ℚ))
    (tate : J → (N → M) → AddCircle (1 : ℚ))
    (loc : (G → M) → H) (kummer : (L ⊗[ℤ] kummerPrimary p) →+ H)
    (U V : ℕ → Type*) [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (res : ∀ n, H →+ U n) (cor : ∀ n, V n →+ T)
    (proj : ∀ n, J → V n) (base : J → T)
    (pairBase : T →+ H →+ AddCircle (1 : ℚ))
    (pairLayer : ∀ n, V n →+ U n →+ AddCircle (1 : ℚ))
    (adj : ∀ n v h, pairLayer n v (res n h) = pairBase (cor n v) h)
    (compat : ∀ n j, cor n (proj n j) = base j)
    (limitPair : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ j, ∃ n, tate j (fun k : N => c k) = pairLayer n (proj n j) (res n (loc c)))
    (kummerPair : ∀ j x n, pairBase (base j) (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) =
      eval n (integral j x))
    (localCond : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → loc c ∈ kummer.range) :
    ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∃ (x : L) (n : ℕ), ∀ j, tate j (fun k : N => c k) = eval n (integral j x) := by
  intro c hc
  obtain ⟨u, hu⟩ := localCond c hc
  obtain ⟨x, n, rfl⟩ := kummerTensorFraction p u
  refine ⟨x, n, fun j => ?_⟩
  obtain ⟨m, hm⟩ := limitPair c hc j
  rw [hm, adj, compat, ← hu, kummerPair]

end
end Q484.Signed
