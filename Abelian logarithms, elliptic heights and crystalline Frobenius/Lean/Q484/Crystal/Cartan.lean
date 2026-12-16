import Mathlib

namespace Q484.Crystal

section
variable {A Ω I : Type*} [AddCommGroup A] [AddCommGroup Ω]
  (d : A →+ Ω) (D : I → A →+ A) (L : I → Ω →+ Ω)
  (ι : I → I → Ω →+ A)

/-- L2680–2690. On a triple overlap, the Cartan homotopies glue the
local Lie derivatives to a total degree-one cocycle. All functions and
forms in the formula have already been restricted to that overlap. -/
theorem cartan_cocycle
    (comm : ∀ i a, d (D i a) = L i (d a))
    (cartan : ∀ i j w, d (ι i j w) = L j w - L i w)
    (exactForm : ∀ i j a, ι i j (d a) = D j a - D i a)
    (add : ∀ i j k w, ι i j w + ι j k w = ι i k w)
    (ω : I → Ω) (f : I → I → A)
    (overlap : ∀ i j, d (f i j) = ω j - ω i)
    (triple : ∀ i j k, f i j + f j k = f i k) :
    (∀ i j, d (D i (f i j) + ι i j (ω j)) = L j (ω j) - L i (ω i)) ∧
    (∀ i j k, (D i (f i j) + ι i j (ω j)) + (D j (f j k) + ι j k (ω k)) =
      D i (f i k) + ι i k (ω k)) := by
  constructor
  · intro i j
    rw [map_add, comm, cartan, overlap, map_sub]
    abel
  · intro i j k
    have h := exactForm i j (f j k)
    rw [overlap, map_sub] at h
    rw [← triple i j k, map_add, ← add i j k]
    rw [show D j (f j k) = ι i j (ω k) - ι i j (ω j) + D i (f j k)
      from (sub_eq_iff_eq_add.mp h.symm)]
    abel

theorem cartan_coboundary
    (comm : ∀ i a, d (D i a) = L i (d a))
    (exactForm : ∀ i j a, ι i j (d a) = D j a - D i a)
    (g : I → A) :
    (∀ i, L i (d (g i)) = d (D i (g i))) ∧
    (∀ i j, D i (g j - g i) + ι i j (d (g j)) = D j (g j) - D i (g i)) := by
  refine ⟨fun i => (comm i _).symm, ?_⟩
  intro i j
  rw [map_sub, exactForm]
  abel

/-- Changing the chosen local lifts changes the total cocycle by a boundary. -/
theorem cartan_change (D' : I → A →+ A) (L' : I → Ω →+ Ω)
    (ι' : I → I → Ω →+ A) (h : I → Ω →+ A)
    (hd : ∀ i a, D' i a - D i a = h i (d a))
    (hl : ∀ i w, L' i w - L i w = d (h i w))
    (hi : ∀ i j w, ι' i j w - ι i j w = h j w - h i w)
    (ω : I → Ω) (f : I → I → A) (overlap : ∀ i j, d (f i j) = ω j - ω i) :
    (∀ i, L' i (ω i) - L i (ω i) = d (h i (ω i))) ∧
    (∀ i j, (D' i (f i j) + ι' i j (ω j)) - (D i (f i j) + ι i j (ω j)) =
      h j (ω j) - h i (ω i)) := by
  refine ⟨fun i => hl i _, ?_⟩
  intro i j
  rw [add_sub_add_comm, hd, hi, overlap, map_sub]
  abel

end
end Q484.Crystal
