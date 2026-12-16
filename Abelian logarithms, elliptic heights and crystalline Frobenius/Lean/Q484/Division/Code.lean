import Mathlib

namespace Q484.Division

abbrev CodeSpace (ι : Type*) (N : ℕ) :=
  (ι → ι → ZMod N) × (ι → ZMod N) × ZMod N

theorem codeSpace_card (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] :
    Fintype.card (CodeSpace ι N) = N ^ (Fintype.card ι ^ 2 + Fintype.card ι + 1) := by
  classical
  simp [CodeSpace, Fintype.card_fun, ZMod.card, pow_add, sq, pow_mul, mul_assoc]

variable {K Ω G ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [AddCommGroup G] [Fintype ι] [DecidableEq ι]
  [DistribMulAction (Ω ≃ₐ[K] Ω) G] {N : ℕ} [NeZero N]

theorem division_primitive_root (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (N : ℕ) [NeZero N] : ∃ ζ : Ω, IsPrimitiveRoot ζ N :=
  HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N

theorem division_fix_roots {ζ : Ω} (hz : IsPrimitiveRoot ζ N)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ζ = ζ) (z : Ω) (h : z ^ N = 1) : σ z = z := by
  obtain ⟨i, _, rfl⟩ := hz.eq_pow_of_pow_eq_one h
  rw [map_pow, hσ]

variable (label : (ι → ZMod N) →+ G)
  (onto : ∀ x : G, N • x = 0 → ∃ v, label v = x)
  (tors : ∀ v, N • label v = 0)
  (Q : G) (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • (N • Q) = N • Q)
  {ζ : Ω} (hz : IsPrimitiveRoot ζ N)

private theorem code_column (σ : Ω ≃ₐ[K] Ω) (i : ι)
    (ht : ∀ v, N • label v = 0) :
    N • (σ • label (Pi.single i 1)) = 0 := by
  rw [← smul_comm σ N, ht, smul_zero]

private theorem code_translation (σ : Ω ≃ₐ[K] Ω)
    (hf : ∀ τ : Ω ≃ₐ[K] Ω, τ • (N • Q) = N • Q) :
    N • (σ • Q - Q) = 0 := by
  rw [smul_sub, ← smul_comm σ N, hf, sub_self]

private theorem code_root (hζ : IsPrimitiveRoot ζ N) (σ : Ω ≃ₐ[K] Ω) :
    ∃ i : ZMod N, ζ ^ i.val = σ ζ := by
  obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one (show (σ ζ) ^ N = 1 by
    rw [← map_pow, hζ.pow_eq_one, map_one])
  exact ⟨i, by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using he⟩

noncomputable def divisionCode (σ : Ω ≃ₐ[K] Ω) : CodeSpace ι N :=
  (fun i => (onto _ (code_column label σ i tors)).choose,
   (onto _ (code_translation Q σ fixed)).choose,
   (code_root hz σ).choose)

private theorem code_expand (v : ι → ZMod N) :
    (∑ i, (v i).val • (Pi.single i 1 : ι → ZMod N)) = v := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [nsmul_eq_mul]
  · intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

include onto tors fixed hz in
theorem divisionCode_eq_fixed {σ τ : Ω ≃ₐ[K] Ω}
    (h : divisionCode label onto tors Q fixed hz σ = divisionCode label onto tors Q fixed hz τ) :
    (∀ x : G, N • x = 0 → (τ⁻¹ * σ) • x = x) ∧
    (τ⁻¹ * σ) • Q = Q ∧ (τ⁻¹ * σ) ζ = ζ := by
  have hc (i : ι) : σ • label (Pi.single i 1) = τ • label (Pi.single i 1) := by
    exact (onto _ (code_column label σ i tors)).choose_spec.symm.trans
      ((congrArg (fun c : CodeSpace ι N => label (c.1 i)) h).trans
        (onto _ (code_column label τ i tors)).choose_spec)
  have hq : σ • Q - Q = τ • Q - Q :=
    (onto _ (code_translation Q σ fixed)).choose_spec.symm.trans
      ((congrArg (fun c : CodeSpace ι N => label c.2.1) h).trans
        (onto _ (code_translation Q τ fixed)).choose_spec)
  have hr : σ ζ = τ ζ :=
    (code_root hz σ).choose_spec.symm.trans
      ((congrArg (fun c : CodeSpace ι N => ζ ^ c.2.2.val) h).trans
        (code_root hz τ).choose_spec)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, rfl⟩ := onto x hx
    have he : σ • label v = τ • label v := by
      rw [← code_expand v, map_sum, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_nsmul, smul_comm σ, smul_comm τ, hc]
    rw [mul_smul, he, inv_smul_smul]
  · have e : σ • Q = τ • Q := sub_left_inj.mp hq
    rw [mul_smul, e, inv_smul_smul]
  · change τ.symm (σ ζ) = ζ
    rw [hr, AlgEquiv.symm_apply_apply]

end Q484.Division
