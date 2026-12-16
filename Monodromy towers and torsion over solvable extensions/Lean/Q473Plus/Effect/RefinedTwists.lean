import Q473Plus.Effect.TupleClearing
namespace Q473Plus.Effect
open Filter
variable {k S J : Type} [Field k] [Field S] [Algebra k S] [Finite J]
    (A : J → Subalgebra k S) (h t : J → Sˣ)

theorem refined_clearing
    (f : J → Sˣ) (d : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(d j) ∈ A q)
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin k (insert (((f j : S) * (h q : S)^(d j))⁻¹) (A q : Set S))) :
    ∀ j, ∃ b : ℕ, ∀ q, ((t j : S) * (f j : S)^b) *
      ((h q : S)^(d j*b) / (t q : S)) ∈ A q := by
  intro j
  have clear (q) : ∀ᶠ b : ℕ in atTop, ((t j : S) * (f j : S)^b) *
      ((h q : S)^(d j*b) / (t q : S)) ∈ A q := by
    let u := (f j : S) * (h q : S)^(d j)
    have hu : u ∈ A q := ratios j q
    have hn : u ≠ 0 := mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _))
    have aux : ∀ x ∈ Algebra.adjoin k (insert u⁻¹ (A q : Set S)),
        ∀ᶠ b : ℕ in atTop, x * u^b ∈ A q := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with e|e
        · subst x
          filter_upwards [eventually_ge_atTop 1] with b hb
          obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
          rw [pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
          exact (A q).pow_mem hu _
        exact Eventually.of_forall fun b => (A q).mul_mem e ((A q).pow_mem hu _)
      | algebraMap c =>
        exact Eventually.of_forall fun _ => (A q).mul_mem ((A q).algebraMap_mem c) ((A q).pow_mem hu _)
      | add x y _ _ hx hy =>
        filter_upwards [hx,hy] with b h₁ h₂
        rw [add_mul]
        exact (A q).add_mem h₁ h₂
      | mul x y _ _ hx hy =>
        obtain ⟨m,hm⟩ := eventually_atTop.mp hx
        obtain ⟨n,hn'⟩ := eventually_atTop.mp hy
        filter_upwards [eventually_ge_atTop (m+n)] with b hb
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [Nat.add_assoc,pow_add,mul_mul_mul_comm]
        exact (A q).mul_mem (hm m le_rfl) (hn' _ (Nat.le_add_right _ _))
    filter_upwards [aux _ (overlap j q)] with b hb
    unfold u at hb
    rw [mul_pow,← pow_mul] at hb
    convert hb using 1
    ring
  exact (eventually_all.mpr clear).exists


variable {X Ω : Type} [Field Ω] [Algebra k Ω] (i : X → J) (ev : ∀ x, A (i x) →ₐ[k] Ω)
theorem refined_twists
    (f : J → Sˣ) (d : J → ℕ)
    (nz : ∀ x, ∀ v : A (i x), (v : S) = (f (i x) : S) * (h (i x) : S)^(d (i x)) → ev x v ≠ 0)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(d j) ∈ A q)
    (clear : ∀ j, ∃ b : ℕ, ∀ q, ((t j : S) * (f j : S)^b) *
      ((h q : S)^(d j*b) / (t q : S)) ∈ A q) :
    ∀ x, ∃ f : S × (∀ j, A j), tupleEval A (i x) (ev x) f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap _ (Localization.Away f) ''
        (⋃ b : ℕ, (tupleSpace A h t (b,-1) : Set (S × (∀ j, A j))))) := by
  apply local_unit_cover (fun b => tupleSpace A h t (b,-1)) (fun x => tupleEval A (i x) (ev x))
  intro x
  obtain ⟨b,hb⟩ := clear (i x)
  let s : S := (t (i x) : S) * (f (i x) : S)^b
  have mem : s ∈ chartSpace A h t (((d (i x)*b : ℕ) : ℤ),-1) := by
    intro q
    simpa only [s,chartFactor,div_eq_mul_inv,Units.val_mul,zpow_natCast,Units.val_pow_eq_pow_val,zpow_neg_one,Units.val_inv_eq_inv_val] using hb q
  let v := tupleMap A h t (((d (i x)*b : ℕ) : ℤ),-1) ⟨s,mem⟩
  refine ⟨v,?_,d (i x)*b,v,⟨⟨s,mem⟩,rfl⟩,IsLocalization.Away.algebraMap_isUnit v⟩
  let u : A (i x) := ⟨_,ratios (i x) (i x)⟩
  have e : chartTuple A h t (((d (i x)*b : ℕ) : ℤ),-1) ⟨s,mem⟩ (i x) = u^b := by
    apply Subtype.ext
    change s * chartFactor h t (((d (i x)*b : ℕ) : ℤ),-1) (i x) = ((u : S)^b)
    simp only [s,chartFactor,Units.val_mul,zpow_natCast,Units.val_pow_eq_pow_val,zpow_neg_one,
      Units.val_inv_eq_inv_val,u,mul_pow,pow_mul]
    field_simp
  change ev x (chartTuple A h t (((d (i x)*b : ℕ) : ℤ),-1) ⟨s,mem⟩ (i x)) ≠ 0
  rw [e,map_pow]
  exact pow_ne_zero b (nz x u rfl)
end Q473Plus.Effect
