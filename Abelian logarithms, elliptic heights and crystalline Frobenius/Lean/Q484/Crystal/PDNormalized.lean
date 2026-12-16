import Q484.Crystal.PDPrimitive

namespace Q484.Crystal
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Module.End R A)

/-- Coefficients in the positive second displacement of the PD triangle. -/
def pdNormalized : Submodule R (ℕ →₀ A) where
  carrier := {c | c 0 = 0 ∧ ∀ i j : ℕ, c (i + (j+1)) = (d ^ i) (c (j+1))}
  zero_mem' := ⟨rfl, fun i j => (map_zero (d ^ i)).symm⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨by simp [ha.1,hb.1], fun i j => ?_⟩
    simp only [Finsupp.add_apply,ha.2 i j,hb.2 i j,map_add]
  smul_mem' := by
    intro r a ha
    refine ⟨by simp [ha.1], fun i j => ?_⟩
    simp only [Finsupp.smul_apply,ha.2 i j,map_smul]

def pdInitial : pdNormalized d →ₗ[R] A where
  toFun c := c.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pdInitial_injective : Function.Injective (pdInitial d) := by
  intro a b h
  change a.val 1 = b.val 1 at h
  apply Subtype.ext
  ext n
  cases n with
  | zero => exact a.property.1.trans b.property.1.symm
  | succ n =>
    exact (a.property.2 n 0).trans ((congrArg (d ^ n) h).trans (b.property.2 n 0).symm)

theorem pdInitial_surjective (hn : ∀ a : A, ∃ N : ℕ, (d ^ N) a = 0) :
    Function.Surjective (pdInitial d) := by
  classical
  intro a
  obtain ⟨N,hN⟩ := hn a
  let f : ℕ →₀ A := {
    toFun := fun n => (d ^ n) a
    support := (Finset.range N).filter fun n => (d ^ n) a ≠ 0
    mem_support_toFun := by
      intro n
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      by_contra! hle
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hle
      apply h
      rw [Nat.add_comm N m,pow_add,Module.End.mul_apply,hN,map_zero] }
  refine ⟨⟨pdPrimitive f, rfl, ?_⟩, ?_⟩
  · intro i j
    rw [← Nat.add_assoc,pdPrimitive_succ,pdPrimitive_succ]
    change (d ^ (i+j)) a = (d ^ i) ((d ^ j) a)
    rw [pow_add,Module.End.mul_apply]
  · change (d ^ (0 : ℕ)) a = a
    simp

def pdNormalizedEquiv (hn : ∀ a : A, ∃ N : ℕ, (d ^ N) a = 0) :
    pdNormalized d ≃ₗ[R] A :=
  LinearEquiv.ofBijective (pdInitial d) ⟨pdInitial_injective d,pdInitial_surjective d hn⟩

theorem pdNormalizedEquiv_symm_apply (hn : ∀ a : A, ∃ N : ℕ, (d ^ N) a = 0)
    (a : A) (n : ℕ) :
    ((pdNormalizedEquiv d hn).symm a).val (n+1) = (d ^ n) a := by
  exact (((pdNormalizedEquiv d hn).symm a).property.2 n 0).trans
    (congrArg (d ^ n) ((pdNormalizedEquiv d hn).apply_symm_apply a))

end
end Q484.Crystal

