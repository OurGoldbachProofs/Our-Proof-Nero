import Mathlib

namespace Q484.Signed

variable {R A B X Y : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/- Lines 3612–3621. Apply to the sequence from Sprung, with B = R.
   We record the maps on representatives as part of the conclusion. -/
theorem quotient_signed_exact (f : A →ₗ[R] B) (g : B →ₗ[R] X) (h : X →ₗ[R] Y)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) (z : A) :
    ∃ (i : (A ⧸ R ∙ z) →ₗ[R] (B ⧸ R ∙ f z)) (j : (B ⧸ R ∙ f z) →ₗ[R] X),
      (∀ a, i ((R ∙ z).mkQ a) = (R ∙ f z).mkQ (f a)) ∧
      (∀ b, j ((R ∙ f z).mkQ b) = g b) ∧
      Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j h ∧
      Function.Surjective h := by
  have him : (R ∙ z).map f = R ∙ f z := by
    rw [Submodule.map_span, Set.image_singleton]
  have hzero : R ∙ z ≤ LinearMap.ker ((R ∙ f z).mkQ.comp f) := by
    intro a ha
    change (R ∙ f z).mkQ (f a) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← him]
    exact ⟨a, ha, rfl⟩
  have hkill : R ∙ f z ≤ LinearMap.ker g := by
    rw [← him]
    rintro _ ⟨a, _, rfl⟩
    exact (hfg _).mpr ⟨a, rfl⟩
  let i := (R ∙ z).liftQ ((R ∙ f z).mkQ.comp f) hzero
  let j := (R ∙ f z).liftQ g hkill
  refine ⟨i, j, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, hh⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (R ∙ z).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (R ∙ z).mkQ_surjective y
    have hm : (R ∙ f z).mkQ (f (a - b)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hxy
    have ha := (Submodule.Quotient.mk_eq_zero (R ∙ f z)).mp hm
    rw [← him] at ha
    obtain ⟨c, hc, he⟩ := ha
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rwa [← hf he]
  · intro x
    obtain ⟨b, rfl⟩ := (R ∙ f z).mkQ_surjective x
    constructor
    · intro hb
      obtain ⟨a, rfl⟩ := (hfg b).mp hb
      exact ⟨(R ∙ z).mkQ a, rfl⟩
    · rintro ⟨a, ha⟩
      obtain ⟨c, rfl⟩ := (R ∙ z).mkQ_surjective a
      rw [← ha]
      exact (hfg (f c)).mpr ⟨c, rfl⟩
  · intro x
    rw [hgh x]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(R ∙ f z).mkQ b, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := (R ∙ f z).mkQ_surjective b
      exact ⟨a, rfl⟩

end Q484.Signed
