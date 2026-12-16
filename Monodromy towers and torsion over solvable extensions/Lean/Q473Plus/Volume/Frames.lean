import Q473Plus.Volume.Atlas

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o)

/-- The equalizer in local frames. -/
def frameSections (l : ∀ o, (T o)ˣ) : Submodule ℂ (∀ i, R i) where
  carrier := {s | ∀ o, F o (s (left o)) = ↑(l o) * G o (s (right o))}
  zero_mem' := by intro o; simp
  add_mem' := by
    intro a b ha hb o
    simp only [Pi.add_apply, map_add, ha o, hb o, mul_add]
  smul_mem' := by
    intro c s hs o
    simp only [Pi.smul_apply, map_smul, hs o, mul_smul_comm]

noncomputable def frameEval (l : ∀ o, (T o)ˣ) (i : I) :
    frameSections left right F G l →ₗ[ℂ] R i :=
  (LinearMap.proj i).comp (frameSections left right F G l).subtype

def twistFrame (l a u : ∀ o, (T o)ˣ) (j : ℕ) (o : O) : (T o)ˣ :=
  a o * u o ^ j * (l o)⁻¹

theorem twist_transition (l a u : ∀ o, (T o)ˣ) (j : ℕ)
    (s : frameSections left right F G (twistFrame l a u j)) (o : O) :
    F o (s.val (left o)) * ↑(l o) =
      ↑(a o) * G o (s.val (right o)) * (↑(u o) : T o) ^ j := by
  rw [s.property o, mul_right_comm, ← Units.val_mul]
  unfold twistFrame
  rw [mul_assoc (a o * u o ^ j), inv_mul_cancel, mul_one]
  simp [mul_right_comm]

noncomputable def fibreMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (x : A) (y : B) (h : y ∣ f x) :
    (A ⧸ Ideal.span ({x} : Set A)) →ₐ[ℂ] (B ⧸ Ideal.span ({y} : Set B)) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp f) (by
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [map_mul]
    exact dvd_mul_of_dvd_left h _)

end Q473Plus.Volume.Cartier
