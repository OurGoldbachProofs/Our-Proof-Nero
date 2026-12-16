import Q473Plus.ErrorProduct
namespace Q473Plus
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem filtration_normalizes (W : ℕ → Subgroup G) (anti : Antitone W)
    (comm : ∀ i j, ⁅W i,W j⁆ ≤ W (i+j)) {i : ℕ} {B : Subgroup G} (inc : B ≤ W i)
    (j : ℕ) : ∀ b ∈ B, ∀ z ∈ W j, b*z*b⁻¹ ∈ W j := by
  intro b hb z hz
  have a : ⁅b,z⁆ ∈ W j := anti (Nat.le_add_left j i)
    (comm i j (Subgroup.commutator_mem_commutator (inc hb) hz))
  simpa [commutatorElement_def, mul_assoc] using (W j).mul_mem a hz

theorem filtration_product (W : ℕ → Subgroup G) (anti : Antitone W)
    (comm : ∀ i j, ⁅W i,W j⁆ ≤ W (i+j)) (B : ℕ → Subgroup G) (r d : ℕ)
    (inc : ∀ h, B h ≤ W (r*2^h)) (step : ∀ h, ⁅B h,B h⁆ ≤ B (h+1)) :
    ∃ U : Subgroup G, B 0 ≤ U ∧ W (r+d) ≤ U ∧
      ∀ h, ∀ x ∈ Subgroup.derivedSeries U h, ∃ b ∈ B h, ∃ z ∈ W (r*2^h+d), x.val = b*z := by
  let P := fun h => errorProduct (B h) (W (r*2^h+d))
    (filtration_normalizes W anti comm (inc h) _)
  have sq (h : ℕ) : ⁅P h,P h⁆ ≤ P (h+1) := by
    apply error_comm_step _ _ _ _ _ _ (step h) (filtration_normalizes W anti comm (inc h) _)
    · exact (Subgroup.commutator_mono (inc h) le_rfl).trans
        ((comm _ _).trans (anti (by rw [pow_succ,← mul_assoc]; omega)))
    · exact (comm _ _).trans (anti (by rw [pow_succ,← mul_assoc]; omega))
  refine ⟨P 0,fun b hb => ⟨b,hb,1,Subgroup.one_mem _,(mul_one _).symm⟩,
    fun z hz => ⟨1,Subgroup.one_mem _,z,by simpa using hz,(one_mul _).symm⟩,?_⟩
  have le (h : ℕ) : (Subgroup.derivedSeries (P 0) h).map (P 0).subtype ≤ P h := by
    induction h with
    | zero => rintro _ ⟨x,_,rfl⟩; exact x.property
    | succ h ih =>
      rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
      exact (Subgroup.commutator_mono ih ih).trans (sq h)
  exact fun h x hx => le h ⟨x,hx,rfl⟩

end Q473Plus
