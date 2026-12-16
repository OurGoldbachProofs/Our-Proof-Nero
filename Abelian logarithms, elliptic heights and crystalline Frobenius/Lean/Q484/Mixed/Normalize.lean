import Q484.Criterion.Mixed
import Q484.Mixed.Torus

namespace Q484.Mixed

/-- Section 5.1, lines 1347–1349. Normalization by rational powers of p
and passage to any positive common multiple preserve torus density. -/
theorem normalized_power_cyclic_dense {K ι : Type*} [Field K] [Fintype ι]
    (tors powers : Subgroup Kˣ) (a b : ι → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : ι → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (f : MvPolynomial ι K)
    (hf : ∀ n : ℕ, MvPolynomial.eval (fun i => (↑((a i / b i) ^ k) : K) ^ n) f = 0) :
    f = 0 := by
  refine torus_cyclic_dense (fun i => (↑((a i / b i) ^ k) : K))
    (fun i => Units.ne_zero _) ?_ f hf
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
