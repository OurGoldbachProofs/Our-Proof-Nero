import Q473Plus.Effect.IntegralTwist
namespace Q473Plus.Effect
open Filter
variable {k S : Type} [Field k] [Field S] [Algebra k S]
    {n : ℕ} {ι : Type} [Finite ι]

theorem chart_clear (z : Fin n → S) (A : Subalgebra k S) (u : S)
    (hu : u ∈ A) (hz : ∀ i, z i * u ∈ A)
    {c : S} (hc : c ∈ Algebra.adjoin k (Set.range z)) :
    ∀ᶠ t : ℕ in atTop, c * u^t ∈ A := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add,pow_one,← mul_assoc]
    exact A.mul_mem (hz i) (A.pow_mem hu _)
  | algebraMap r => exact Eventually.of_forall fun t => A.mul_mem (A.algebraMap_mem r) (A.pow_mem hu _)
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with t h g
    rw [add_mul]
    exact A.add_mem h g
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := eventually_atTop.mp hx
    obtain ⟨l,hl⟩ := eventually_atTop.mp hy
    filter_upwards [eventually_ge_atTop (m+l)] with t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc,pow_add,mul_mul_mul_comm]
    exact A.mul_mem (hm m le_rfl) (hl _ (Nat.le_add_right _ _))

theorem chart_integral (z : Fin n → S) (A : Subalgebra k S) (u : S)
    (hu : u ∈ A) (hz : ∀ i, z i * u ∈ A)
    [IsIntegrallyClosed A] [IsFractionRing A S]
    {x : S} (hx : IsIntegral (Algebra.adjoin k (Set.range z)) x) :
    ∀ᶠ t : ℕ in atTop, x * u^t ∈ A := by
  obtain ⟨m,c,e⟩ := monic_relation _ hx
  have clear : ∀ᶠ t : ℕ in atTop, ∀ i, (c i : S) * u^t ∈ A :=
    eventually_all.mpr fun i => chart_clear z A u hu hz (c i).property
  filter_upwards [clear] with t ht
  have h := integral_twist A x (u^t) (fun i => (c i : S)) e (A.pow_mem hu _) ht
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff S).mp (inferInstance : IsIntegrallyClosed A) h
  exact ha ▸ a.property
end Q473Plus.Effect
