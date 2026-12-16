import Mathlib

namespace Q484.Crystal

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Coefficients are indexed by the divided monomials X^[n]. -/
noncomputable def pdDiff : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) := by
  classical
  exact {
    toFun := fun f => {
      toFun := fun n => f (n+1)
      support := (f.support.image Nat.pred).filter fun n => f (n+1) ≠ 0
      mem_support_toFun := by
        intro n
        rw [Finset.mem_filter]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        exact
          Finset.mem_image.mpr ⟨n+1, Finsupp.mem_support_iff.mpr h, rfl⟩ }
    map_add' := by intro f g; ext n; rfl
    map_smul' := by intro a f; ext n; rfl }

noncomputable def pdPrimitive : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) where
  toFun f := {
    toFun := fun n => Nat.casesOn (motive := fun _ => A) n 0 (fun j => f j)
    support := f.support.image Nat.succ
    mem_support_toFun := by
      intro n
      cases n with
      | zero => simp
      | succ n => simp [Finsupp.mem_support_iff] }
  map_add' f g := by
    ext n
    cases n with
    | zero => exact (zero_add (0 : A)).symm
    | succ n => rfl
  map_smul' a f := by
    ext n
    cases n with
    | zero => exact (show a • (0 : A) = 0 from smul_zero a).symm
    | succ n => rfl

@[simp] theorem pdDiff_apply (f : ℕ →₀ A) (n : ℕ) : pdDiff f n = f (n+1) := rfl
@[simp] theorem pdPrimitive_zero (f : ℕ →₀ A) : pdPrimitive f 0 = 0 := rfl
@[simp] theorem pdPrimitive_succ (f : ℕ →₀ A) (n : ℕ) : pdPrimitive f (n+1) = f n := rfl

@[simp] theorem pdDiff_primitive (f : ℕ →₀ A) : pdDiff (pdPrimitive f) = f := by
  ext n
  rfl

theorem pdPrimitive_diff (f : ℕ →₀ A) :
    pdPrimitive (pdDiff f) = f - Finsupp.single 0 (f 0) := by
  ext n
  cases n <;> simp

theorem pdPrimitive_unique (f g : ℕ →₀ A) (hg : pdDiff g = f) (h0 : g 0 = 0) :
    g = pdPrimitive f := by
  rw [← hg, pdPrimitive_diff, h0, Finsupp.single_zero, sub_zero]

theorem pdPrimitive_exists_unique (f : ℕ →₀ A) :
    ∃! g : ℕ →₀ A, pdDiff g = f ∧ g 0 = 0 :=
  ⟨pdPrimitive f, ⟨pdDiff_primitive f, rfl⟩, fun g h => pdPrimitive_unique f g h.1 h.2⟩

theorem pdPrimitive_single (n : ℕ) (a : A) :
    pdPrimitive (Finsupp.single n a) = Finsupp.single (n+1) a := by
  ext i
  cases i <;> simp [Finsupp.single_apply]

theorem pdDiff_baseChange (u : A →+* B) (f : ℕ →₀ A) :
    pdDiff (Finsupp.mapRange u u.map_zero f) = Finsupp.mapRange u u.map_zero (pdDiff f) := by
  ext n
  rfl

theorem pdPrimitive_baseChange (u : A →+* B) (f : ℕ →₀ A) :
    pdPrimitive (Finsupp.mapRange u u.map_zero f) =
      Finsupp.mapRange u u.map_zero (pdPrimitive f) := by
  ext n
  cases n <;> simp

end Q484.Crystal

