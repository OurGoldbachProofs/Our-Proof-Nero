import Mathlib

namespace Q473Plus.Lie.Greenberg

theorem imageAdjoin {U V : Type*} (g : U → V) (a : U) (F : Set U) :
    g '' insert a F = insert (g a) (g '' F) := by
  ext y
  simp only [Set.mem_image,Set.mem_insert_iff]
  aesop

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

def rational (F : Set A) : Ideal B := Ideal.span (f '' F)

theorem strict_adjoin (F : Set A) (a : A) (ha : f a ∉ rational f F) :
    rational f F < rational f (insert a F) := by
  refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono (Set.subset_insert _ _))) ?_
  exact fun h => ha (h (Ideal.subset_span ⟨a,Set.mem_insert a F,rfl⟩))

theorem nonprime_split (clearDen : ∀ b : B, ∃ a : A, ∃ u : Bˣ, f a = (u : B)*b)
    (I : Ideal B) (proper : I ≠ ⊤) (bad : ¬ I.IsPrime) :
    ∃ a b : A, f a ∉ I ∧ f b ∉ I ∧ f (a*b) ∈ I := by
  by_contra! h
  apply bad
  refine ⟨proper, ?_⟩
  intro x y hxy
  by_contra! hn
  obtain ⟨a,u,ha⟩ := clearDen x
  obtain ⟨b,v,hb⟩ := clearDen y
  have neg (z : B) (w : Bˣ) (hz : z ∉ I) : (w : B)*z ∉ I := by
    intro hmem
    apply hz
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using I.mul_mem_left (↑w⁻¹ : B) hmem
  apply h a b (by rw [ha]; exact neg x u hn.1) (by rw [hb]; exact neg y v hn.2)
  rw [map_mul,ha,hb,mul_mul_mul_comm]
  exact I.mul_mem_left _ hxy

/-- Only prime systems need smooth charts. Splitting a nonprime system
requires two new generators and never requires a primary decomposition. -/
theorem by_adjoining [IsNoetherianRing B]
    (clearDen : ∀ b : B, ∃ a : A, ∃ u : Bˣ, f a = (u : B)*b)
    (P : Set A → Prop)
    (unit : ∀ F : Set A, F.Finite → rational f F = ⊤ → P F)
    (prime : ∀ F : Set A, F.Finite → (rational f F).IsPrime →
      (∀ a, f a ∉ rational f F → P (insert a F)) → P F)
    (split : ∀ F : Set A, F.Finite → ∀ a b, f (a*b) ∈ rational f F →
      P (insert a F) → P (insert b F) → P F)
    (F : Set A) (hF : F.Finite) : P F := by
  have main : ∀ I : Ideal B, ∀ G : Set A, G.Finite → rational f G = I → P G := by
    intro I
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro G hg he
      subst I
      have nextStep (a : A) (ha : f a ∉ rational f G) : P (insert a G) :=
        ih _ (strict_adjoin f G a ha) _ (hg.insert a) rfl
      by_cases hu : rational f G = ⊤
      · exact unit G hg hu
      by_cases hp : (rational f G).IsPrime
      · exact prime G hg hp nextStep
      obtain ⟨a,b,ha,hb,hab⟩ := nonprime_split f clearDen _ hu hp
      exact split G hg a b hab (nextStep a ha) (nextStep b hb)
  exact main _ F hF rfl

end Q473Plus.Lie.Greenberg
