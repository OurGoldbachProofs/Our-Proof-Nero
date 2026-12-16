import Q473Plus.Effect.SectionStage
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K S Ω X : Type} [Field K] [CommRing S] [Algebra K S] [Field Ω] [Algebra K Ω]
    {ι : Type} [Fintype ι]

theorem twist_generation (V : Submodule K S) (T : ℕ → Submodule K S)
    (ev : X → S →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ V, ev x s ≠ 0)
    (step : ∀ b, T b * V ≤ T (b+1)) (d : ι → ℕ)
    (cover : ∀ x, ∃ i, ∃ s ∈ T (d i), ev x s ≠ 0) :
    ∀ᶠ b in atTop, ∀ x, ∃ s ∈ T b, ev x s ≠ 0 := by
  filter_upwards [eventually_ge_atTop (∑ i, d i)] with b hb
  intro x
  obtain ⟨i,s,hs,es⟩ := cover x
  obtain ⟨v,hv,evv⟩ := coordinates x
  have hi : d i ≤ b := (Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨s*v^k,?_,by rw [map_mul,map_pow]; exact mul_ne_zero es (pow_ne_zero _ evv)⟩
  clear hb hi
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    exact step _ (Submodule.mul_mem_mul ih hv)

theorem twist_test (V : Submodule K S) (T : ℕ → Submodule K S)
    (ev : X → S →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ V, ev x s ≠ 0)
    (step : ∀ b, T b * V ≤ T (b+1)) (d : ι → ℕ)
    (cover : ∀ x, ∃ i, ∃ s ∈ T (d i), ev x s ≠ 0)
    (test : ℕ → Bool) (exactTest : ∀ b, test b = true ↔ ∀ x, ∃ s ∈ T b, ev x s ≠ 0) :
    ∀ᶠ b in atTop, test b = true :=
  (twist_generation V T ev coordinates step d cover).mono fun b h => (exactTest b).mpr h
end Q473Plus.Effect
