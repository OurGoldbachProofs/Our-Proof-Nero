import Q473Plus.Lie.Radical
import Q473Plus.Lie.Jacobian

namespace Q473Plus.Lie.Greenberg

variable {X R : Type*} [CommRing R] [IsDomain R] {p : R}

theorem components (hp : Prime p) (near : ℕ → X → X → Prop)
    (F : Set (X → R)) {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι → Set (X → R)) (sub : ∀ i, F ⊆ G i)
    {e c A : ℕ} (he : 0 < e) (ha : 0 < A)
    (rep : ∀ f : ι → (X → R), (∀ i, f i ∈ G i) → ∃ u : R, ¬ p^(c+1) ∣ u ∧
       (fun x => u * (∏ i, f i x)^e) ∈ Ideal.span F)
    (lift : ∀ i, Lifts p near (G i) A) :
    Lifts p near F (e * (Fintype.card ι * A) + c) := by
  classical
  intro n hn x hx
  have hpow : e*(Fintype.card ι*(A*n))+c ≤ (e*(Fintype.card ι*A)+c)*n := by
    rw [add_mul, mul_assoc e, mul_assoc (Fintype.card ι)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c hn) _
  let I := Ideal.span ({p^(e*(Fintype.card ι*(A*n))+c)} : Set R)
  have hspan : Ideal.span F ≤ Ideal.comap (Pi.evalRingHom (fun _ : X => R) x) I := by
    apply Ideal.span_le.mpr
    intro f hf
    change f x ∈ I
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow p hpow).trans (hx f hf))
  have branch : ∃ i, ∀ z ∈ (fun f : X → R => f x) '' G i, p^(A*n) ∣ z := by
    apply component hp _ (c := c) he (Nat.mul_pos ha hn)
    intro z hz
    choose f hf hfx using hz
    obtain ⟨u,hu,h⟩ := rep f hf
    refine ⟨u,hu,?_⟩
    have hm : u * (∏ i, f i x)^e ∈ I := hspan h
    have eq : (fun i => f i x) = z := funext hfx
    rw [show (∏ i, f i x) = ∏ i, z i from congrArg (fun w : ι → R => ∏ i, w i) eq] at hm
    exact Ideal.mem_span_singleton.mp hm
  obtain ⟨i, hi⟩ := branch
  obtain ⟨y,hy,hzero⟩ := lift i n hn x (fun f hf => hi _ ⟨f,hf,rfl⟩)
  exact ⟨y,hy,fun f hf => hzero f (sub i hf)⟩

end Q473Plus.Lie.Greenberg
