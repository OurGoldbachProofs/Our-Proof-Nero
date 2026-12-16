import Q484.Crystal.PDPrimitive

namespace Q484.Crystal

variable {A ι : Type*} [CommRing A]

/-- Partial derivatives shift the corresponding divided-power index.
No support bound is needed, so this applies to completed PD series too. -/
theorem pdPrimitive_multi_unique [DecidableEq ι] (f g : (ι → ℕ) → A)
    (h : ∀ (i : ι) (n : ι → ℕ), f (n + Pi.single i 1) = g (n + Pi.single i 1))
    (h0 : f 0 = g 0) : f = g := by
  funext n
  by_cases hn : n = 0
  · rw [hn, h0]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change n i ≠ 0 at hi
  have he : n - Pi.single i 1 + Pi.single i 1 = n := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    simp [Pi.single_eq_of_ne hj]
  exact (congrArg f he).symm.trans ((h i (n - Pi.single i 1)).trans (congrArg g he))

def pdDiffLeft (f : ℕ → ℕ → A) (i j : ℕ) : A := f (i+1) j
def pdDiffRight (f : ℕ → ℕ → A) (i j : ℕ) : A := f i (j+1)

omit [CommRing A] in
theorem pdPrimitive_two_unique (f g : ℕ → ℕ → A)
    (hl : pdDiffLeft f = pdDiffLeft g) (hr : pdDiffRight f = pdDiffRight g)
    (h0 : f 0 0 = g 0 0) : f = g := by
  funext i j
  cases i with
  | succ i => exact congrFun (congrFun hl i) j
  | zero =>
    cases j with
    | zero => exact h0
    | succ j => exact congrFun (congrFun hr 0) j

/-- The two variables are the successive increments on a triple product.
At zero increments all three points coincide. -/
theorem pdPrimitive_three_add (u v w : ℕ → ℕ → A)
    (hl : pdDiffLeft u + pdDiffLeft v = pdDiffLeft w)
    (hr : pdDiffRight u + pdDiffRight v = pdDiffRight w)
    (hu : u 0 0 = 0) (hv : v 0 0 = 0) (hw : w 0 0 = 0) : u + v = w := by
  exact pdPrimitive_two_unique _ _ hl hr (by simp [hu,hv,hw])

/-- Coefficients of F(X+Y) − F(X) for a primitive F.
The divided-power addition law gives coefficient F[i+j] in bidegree (i,j). -/
noncomputable def pdPrimitive_increment (f : ℕ →₀ A) (i j : ℕ) : A :=
  pdPrimitive f (i+j) - if j = 0 then pdPrimitive f i else 0

theorem pdPrimitive_increment_right (f : ℕ →₀ A) (i j : ℕ) :
    pdDiffRight (pdPrimitive_increment f) i j = f (i+j) := by
  simp [pdDiffRight, pdPrimitive_increment, ← Nat.add_assoc]

theorem pdPrimitive_increment_left (f : ℕ →₀ A) (i j : ℕ) :
    pdDiffLeft (pdPrimitive_increment f) i j = f (i+j) - if j = 0 then f i else 0 := by
  simp [pdDiffLeft, pdPrimitive_increment, Nat.succ_add]

theorem pdPrimitive_increment_add (f : ℕ →₀ A) (i j : ℕ) :
    (if j = 0 then pdPrimitive f i else 0) + pdPrimitive_increment f i j =
      pdPrimitive f (i+j) := by
  unfold pdPrimitive_increment
  abel

end Q484.Crystal

