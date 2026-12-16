import Q473Plus.Lie.Components

namespace Q473Plus.Lie.Greenberg

variable {X R : Type*} [CommRing R] [IsDomain R]

/-- Numeric tree, independent of the residue characteristic. -/
inductive Tree where
  | trivial
  | unit (loss : ℕ)
  | minor (lower : Tree)
  | radical (r e c : ℕ) (child : Fin (r+1) → Tree)

def cost : Tree → ℕ
  | .trivial => 1
  | .unit c => c+1
  | .minor T => 2 * cost T + 2
  | .radical r e c child =>
    (e+1) * ((r+1) * (1 + Finset.univ.sup (fun i => cost (child i)))) + c

def Valid (p : R) (near : ℕ → X → X → Prop) : Tree → Set (X → R) → Prop
  | .trivial, F => ∀ f ∈ F, ∀ x, f x = 0
  | .unit c, F => ∃ u : R, ¬ p^(c+1) ∣ u ∧ (fun _ : X => u) ∈ Ideal.span F
  | .minor T, F => ∃ G ⊆ F, ∃ q J : X → R,
      (∀ n x y, near n x y → p^n ∣ q x - q y) ∧
      (∀ y, (∀ g ∈ G, g y = 0) → ∀ f ∈ F, q y * f y = 0) ∧
      (∀ (k n : ℕ) (x : X), 2*n ≤ k → (¬ p^n ∣ J x) →
        (∀ g ∈ G, p^k ∣ g x) → ∃ y, near (k-n) x y ∧ ∀ g ∈ G, g y = 0) ∧
      Valid p near T (insert (fun x => q x * J x) F)
  | .radical r e c child, F =>
      ∃ G : Fin (r+1) → Set (X → R), (∀ i, F ⊆ G i) ∧
        (∀ f : Fin (r+1) → (X → R), (∀ i, f i ∈ G i) → ∃ u : R, ¬ p^(c+1) ∣ u ∧
          (fun x => u * (∏ i, f i x)^(e+1)) ∈ Ideal.span F) ∧
        ∀ i, Valid p near (child i) (G i)

theorem sound {p : R} (hp : Prime p) (near : ℕ → X → X → Prop)
    (refl : ∀ n x, near n x x)
    (weak : ∀ {n m x y}, n ≤ m → near m x y → near n x y)
    (T : Tree) (F : Set (X → R)) (v : Valid p near T F) :
    Lifts p near F (cost T) := by
  induction T generalizing F with
  | trivial =>
    rw [Valid] at v
    exact fun n _ x _ => ⟨x, refl n x, fun f hf => v f hf x⟩
  | unit c =>
    rw [Valid] at v
    obtain ⟨u, hu, h⟩ := v
    intro n hn x hx
    let I := Ideal.span ({p^(c+1)} : Set R)
    have hspan : Ideal.span F ≤ Ideal.comap (Pi.evalRingHom (fun _ : X => R) x) I := by
      apply Ideal.span_le.mpr
      intro f hf
      change f x ∈ I
      rw [cost] at hx
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow p (Nat.le_mul_of_pos_right _ hn)).trans (hx f hf))
    exact (hu (Ideal.mem_span_singleton.mp (show u ∈ I from hspan h))).elim
  | minor T ih =>
    rw [Valid] at v
    obtain ⟨G,hG,q,J,hq,hkill,hh,v⟩ := v
    exact jacobian p near weak F G hG q J hq hkill hh (ih _ v)
  | radical r e c child ih =>
    rw [Valid] at v
    obtain ⟨G,hG,rep,v⟩ := v
    have aux := components hp near F G hG (Nat.succ_pos e)
      (A := 1 + Finset.univ.sup (fun j => cost (child j))) (by omega) rep
    rw [Fintype.card_fin] at aux
    apply aux
    intro i n hn x hx
    apply ih i _ (v i) n hn x
    intro f hf
    have hle : cost (child i) ≤ Finset.univ.sup (fun j => cost (child j)) :=
      Finset.le_sup (f := fun j => cost (child j)) (Finset.mem_univ i)
    exact (pow_dvd_pow p (Nat.mul_le_mul_right n (by omega))).trans (hx f hf)

end Q473Plus.Lie.Greenberg
