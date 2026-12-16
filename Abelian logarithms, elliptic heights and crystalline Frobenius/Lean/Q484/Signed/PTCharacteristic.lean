import Q484.Signed.Quotient

namespace Q484.Signed

variable {R A B X Y : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/- Lines 3612–3622. Split the four-term sequence at its actual image. -/
theorem pt_image_sequences (i : A →ₗ[R] B) (j : B →ₗ[R] X) (k : X →ₗ[R] Y)
    (hi : Function.Injective i) (hij : Function.Exact i j)
    (hjk : Function.Exact j k) (hk : Function.Surjective k) :
    (Function.Injective i ∧ Function.Exact i j.rangeRestrict ∧
      Function.Surjective j.rangeRestrict) ∧
    (Function.Injective j.range.subtype ∧ Function.Exact j.range.subtype k ∧
      Function.Surjective k) := by
  refine ⟨⟨hi, ?_, ?_⟩, ⟨Subtype.val_injective, ?_, hk⟩⟩
  · intro b
    rw [← hij b]
    exact ⟨fun h => congrArg (fun x : j.range => x.val) h, fun h => Subtype.ext h⟩
  · rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  · intro x
    rw [hjk x]
    constructor
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property

/- The two multiplicativity inputs are the characteristic-ideal theorem
   for short exact sequences of finitely generated torsion modules,
   specialized to the two possible rows. χ chooses a generator for the
   image module. h, col, ξ, g are the four characteristic generators. -/
theorem pt_characteristic (f : A →ₗ[R] B) (j : B →ₗ[R] X) (k : X →ₗ[R] Y)
    (hf : Function.Injective f) (hfj : Function.Exact f j)
    (hjk : Function.Exact j k) (hk : Function.Surjective k) (z : A)
    (χ : Submodule R X → R) (h col ξ g : R)
    (left : ∀ (W : Submodule R X) (u : (A ⧸ R ∙ z) →ₗ[R] (B ⧸ R ∙ f z))
        (v : (B ⧸ R ∙ f z) →ₗ[R] W), Function.Injective u → Function.Exact u v →
        Function.Surjective v → Associated col (h * χ W))
    (right : ∀ (W : Submodule R X), Function.Injective W.subtype →
        Function.Exact W.subtype k → Function.Surjective k → Associated ξ (χ W * g)) :
    Associated (col * g) (ξ * h) := by
  obtain ⟨u, v, _, _, hu, huv, hvk, hs⟩ := quotient_signed_exact f j k hf hfj hjk hk z
  obtain ⟨⟨a, b, c⟩, ⟨d, e, l⟩⟩ := pt_image_sequences u v k hu huv hvk hs
  have h₁ := left v.range u v.rangeRestrict a b c
  have h₂ := right v.range d e l
  obtain ⟨s, hs'⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have hl : Associated (col * g) (h * χ v.range * g) :=
    ⟨s, by rw [mul_right_comm, hs']⟩
  have hr : Associated (ξ * h) (h * χ v.range * g) :=
    ⟨t, by rw [mul_right_comm, ht]; ring⟩
  exact hl.trans hr.symm

end Q484.Signed
