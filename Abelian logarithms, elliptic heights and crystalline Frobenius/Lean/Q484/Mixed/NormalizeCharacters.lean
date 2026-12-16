import Q484.Criterion.Mixed

namespace Q484.Mixed

/-- No nontrivial integral character becomes trivial after normalizing
the coordinates and taking a positive common power. -/
theorem normalized_characters {K T : Type*} [Field K] [Fintype T]
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) :
    ∀ z : T → ℤ, (∏ i, (↑((a i / b i) ^ k) : K) ^ z i) = 1 → z = 0 := by
  intro z hz
  have hprod : (∏ i, (a i / b i) ^ ((k : ℤ) * z i)) = 1 := by
    apply Units.coeHom_injective
    rw [map_prod, map_one]
    simp only [zpow_mul, zpow_natCast, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
    exact hz
  have hm := Q484.Criterion.mixed_normalize_independent tors powers a b hb hind
    (fun i => (k : ℤ) * z i) (by rw [hprod]; exact tors.one_mem)
  funext i
  have hi : (k : ℤ) * z i = 0 := congrFun hm i
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hk.ne')

end Q484.Mixed
