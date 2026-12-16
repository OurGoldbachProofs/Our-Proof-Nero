import Q473Plus.Lie.Stratum
import Q473Plus.Lie.LiftTree

namespace Q473Plus.Lie.Greenberg

inductive Stratification where
  | zero
  | cover (r : ℕ) (part : Fin r → Stratification)
  | openPart (D degree : ℕ) (lift : Tree) (closed : Stratification)

def constant : Stratification → ℕ
  | .zero => 1
  | .cover r part => 1 + Finset.univ.sup fun i => constant (part i)
  | .openPart D n T C => max (constant C) (20 * cost T * constant C * D * (n+1))

theorem constant_pos (T : Stratification) : 0 < constant T := by
  induction T with
  | zero => exact Nat.zero_lt_one
  | cover => rw [constant]; omega
  | openPart D n T C ih => exact lt_of_lt_of_le ih (le_max_left _ _)

variable {X R S W : Type*} [CommRing R] [IsDomain R] [CommRing S]

def Covers (p : R) (π : S) (near : ℕ → X → X → Prop) (f : X → R)
    (detect residual split : X → ℕ → W → S) :
    Stratification → Set (X → R) → Prop
  | .zero, F => ∀ x, (∀ g ∈ F, g x = 0) → f x = 0
  | .cover r part, F => ∃ G : Fin r → Set (X → R),
      (∀ x, (∀ g ∈ F, g x = 0) → ∃ i, ∀ g ∈ G i, g x = 0) ∧
      ∀ i, Covers p π near f detect residual split (part i) (G i)
  | .openPart D n T C, F => ∃ q : X → R, Valid p near T (insert q F) ∧
      Covers p π near f detect residual split C (insert q F) ∧
      ∀ t x, (∀ g ∈ F, g x = 0) → (¬ p^(t+1) ∣ f x) →
        (¬ p^(cost T*(20*(constant C*(t+1)))) ∣ q x) →
        ∃ s w, 1 ≤ s ∧ s ≤ 20 * cost T * constant C * D * (n+1) * (t+1) ∧
          detect x s w ∣ π^(2*s) ∧ residual x s w = 0 ∧ split x s w = 0

theorem stratified {p : R} (hp : Prime p) (π : S) (unit : ∀ z, IsUnit (1 + π*z))
    (near : ℕ → X → X → Prop) (refl : ∀ n x, near n x x)
    (weak : ∀ {n m x y}, n ≤ m → near m x y → near n x y)
    (f : X → R) (detect residual split : X → ℕ → W → S)
    (hf : ∀ n x y, near n x y → p^n ∣ f x - f y)
    (stable : ∀ n x y, near n x y → ∀ s w,
      π^n ∣ detect x s w - detect y s w ∧
      π^n ∣ residual x s w - residual y s w ∧
      π^n ∣ split x s w - split y s w)
    (T : Stratification) (F : Set (X → R))
    (cert : Covers p π near f detect residual split T F)
    (t : ℕ) (x : X) (hx : ∀ g ∈ F, g x = 0) (hfx : ¬ p^(t+1) ∣ f x) :
    ∃ s w, 1 ≤ s ∧ s ≤ constant T * (t+1) ∧ Witness π detect residual split x s w := by
  induction T generalizing F x t with
  | zero =>
    rw [Covers] at cert
    exact (hfx (by rw [cert x hx]; exact dvd_zero _)).elim
  | cover r part ih =>
    rw [Covers] at cert
    obtain ⟨G,hG,v⟩ := cert
    obtain ⟨i,hi⟩ := hG x hx
    obtain ⟨s,w,hs,hb,hw⟩ := ih i (G i) (v i) t x hi hfx
    refine ⟨s,w,hs,hb.trans (Nat.mul_le_mul_right _ ?_),hw⟩
    rw [constant]
    have hle : constant (part i) ≤ Finset.univ.sup (fun j => constant (part j)) :=
      Finset.le_sup (f := fun j => constant (part j)) (Finset.mem_univ i)
    omega
  | openPart D n T C ih =>
    rw [Covers] at cert
    obtain ⟨q,v,lower,op⟩ := cert
    exact stratum p π unit near F q f detect residual split hf stable (constant_pos C)
      (sound hp near refl weak T _ v) (ih _ lower) op t x hx hfx

end Q473Plus.Lie.Greenberg
