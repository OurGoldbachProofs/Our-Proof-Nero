import Q484.Mixed.Laurent
import Q484.Mixed.SchemeTorus
import Q484.Criterion.Mixed
import Q484.Local.SeparateSections

namespace Q484.Mixed
open PrimeSpectrum Q484.Local

variable {K ι : Type} [Field K] [Fintype ι]

/-- Scheme-theoretic support of the powers is dense already on the
base-field spectrum, with no algebraic closure hypothesis. -/
theorem torus_support_dense (x : ι → Kˣ)
    (hind : ∀ z : ι → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0) :
    DenseRange (fun n : ℕ => chartPrime (K := K)
      (torusPoint (fun i => x i ^ (n + 1)))) := by
  rw [denseRange_iff_closure_range, ← zeroLocus_vanishingIdeal_eq_closure,
    zeroLocus_eq_univ_iff]
  intro f hf
  have hz : f = 0 := by
    apply laurent_cyclic_dense x hind
    rintro (_ | n) hn
    · omega
    exact (mem_vanishingIdeal _ _).mp hf
      (chartPrime (K := K) (torusPoint (fun i => x i ^ (n + 1)))) ⟨n, rfl⟩
  rw [hz]
  exact Ideal.zero_mem _

theorem normalized_torus_support_dense
    (tors powers : Subgroup Kˣ) (a b : ι → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : ι → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) :
    DenseRange (fun n : ℕ => chartPrime (K := K)
      (torusPoint (fun i => ((a i / b i) ^ k) ^ (n + 1)))) := by
  apply torus_support_dense (fun i => (a i / b i) ^ k)
  intro z hz
  have hprod : (∏ i, (a i / b i) ^ ((k : ℤ) * z i)) = 1 := by
    apply Units.coeHom_injective
    rw [map_prod, map_one]
    simp only [zpow_mul, zpow_natCast, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
    exact hz
  have hm := Criterion.mixed_normalize_independent tors powers a b hb hind
    (fun i => (k : ℤ) * z i) (by rw [hprod]; exact tors.one_mem)
  funext i
  have hi : (k : ℤ) * z i = 0 := congrFun hm i
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hk.ne')

end Q484.Mixed
