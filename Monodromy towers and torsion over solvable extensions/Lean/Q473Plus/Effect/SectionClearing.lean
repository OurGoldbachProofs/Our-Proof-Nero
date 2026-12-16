import Q473Plus.Effect.SectionMultiplication
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [Fintype ι]

theorem finite_section_clearing (V : Submodule K S) (Y : ι → Submodule K S)
    (degree clear : ι → ℕ)
    (hc : ∀ i, Y i * V^(clear i) ≤ V^(degree i + clear i))
    (M : ℕ → Submodule K S)
    (gen : ∀ᶠ b in atTop, M b ≤ ⨆ i, Y i * V^(b-degree i)) :
    ∀ᶠ b in atTop, M b ≤ V^b := by
  filter_upwards [gen,eventually_ge_atTop (∑ i, (degree i + clear i))] with b h hb
  refine h.trans (iSup_le fun i => ?_)
  have hi : degree i + clear i ≤ b :=
    (Finset.single_le_sum (f := fun j => degree j + clear j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hb
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hi
  rw [show b-degree i = clear i + q by omega,pow_add,← mul_assoc,hq,pow_add V (degree i+clear i)]
  exact mul_le_mul_left (hc i) _

theorem eventual_product_surjective {a : ℕ} (ha : 0 < a) {m n : ℕ → ℕ}
    (V : Submodule K S) (M : ℕ → Submodule K S)
    (high : ∀ᶠ b in atTop, M b ≤ V^b)
    (A : ∀ b, Matrix (Fin (m b)) (Fin a → Fin (n b)) K)
    (x : ∀ b, Fin (n b) → S) (E : ∀ b, (Fin (m b) → K) →ₗ[K] S)
    (inj : ∀ b, Function.Injective (E b))
    (col : ∀ b w, E b ((A b).col w) = ∏ i, x b (w i))
    (base : ∀ b, V^b ≤ Submodule.span K (Set.range (x b)))
    (target : ∀ b, LinearMap.range (E b) ≤ M (b*a)) :
    ∀ᶠ b in atTop, Function.Surjective (A b).mulVec := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 high
  filter_upwards [eventually_ge_atTop k] with b hb
  exact product_of_embedding (A b) (x b) (E b) (inj b) (col b) V b (base b)
    ((target b).trans (hk _ (hb.trans (Nat.le_mul_of_pos_right _ ha))))
end Q473Plus.Effect
