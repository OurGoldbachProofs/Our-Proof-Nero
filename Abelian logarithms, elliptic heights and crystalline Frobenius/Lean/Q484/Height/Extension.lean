import Mathlib

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

-- Lines 2349–2351. A fixed positive multiple kills the finite quotient.
def heightMultiple (H : AddSubgroup G) (n : ℕ) (hn : ∀ x : G, n • x ∈ H) :
    G →+ H where
  toFun x := ⟨n • x, hn x⟩
  map_zero' := Subtype.ext (smul_zero n)
  map_add' x y := Subtype.ext (smul_add n x y)

def HeightBiadditive {A : Type*} [AddCommGroup A] (b : A → A → K) : Prop :=
  (∀ x y z, b (x+y) z = b x z + b y z) ∧
  (∀ x y z, b x (y+z) = b x y + b x z)

omit [CharZero K] in
theorem heightScale {A : Type*} [AddCommGroup A] (b : A → A → K)
    (hb : HeightBiadditive b) (n : ℕ) (x y : A) :
    b (n • x) (n • y) = (n : K)^2 * b x y := by
  let f : A →+ K := AddMonoidHom.mk' (fun t => b t (n • y)) (fun u v => hb.1 u v _)
  let g : A →+ K := AddMonoidHom.mk' (b x) (hb.2 x)
  have l : b (n • x) (n • y) = n • b x (n • y) := map_nsmul f n x
  have r : b x (n • y) = n • b x y := map_nsmul g n y
  rw [l, r, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem heightBilinearUnique (H : AddSubgroup G) (n : ℕ) (npos : 0 < n)
    (hn : ∀ x : G, n • x ∈ H) (b : H → H → K) (B : G → G → K)
    (hB : HeightBiadditive B) (hr : ∀ x y : H, B x y = b x y) :
    B = fun x y => b (heightMultiple H n hn x) (heightMultiple H n hn y) / (n : K)^2 := by
  funext x y
  apply (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr npos.ne' : (n : K) ≠ 0))).mpr
  rw [← hr]
  change B x y * (n : K)^2 = B (n • x) (n • y)
  rw [heightScale B hB, mul_comm]

theorem heightExtension (H : AddSubgroup G) (n : ℕ) (npos : 0 < n)
    (hn : ∀ x : G, n • x ∈ H) (b : H → H → K)
    (hb : HeightBiadditive b) (hs : ∀ x y, b x y = b y x)
    (q : H → K) (hd : ∀ x, b x x = q x) :
    ∃! B : G → G → K, HeightBiadditive B ∧ (∀ x y, B x y = B y x) ∧
      (∀ x y : H, B x y = b x y) ∧
      (∀ x : G, B x x = q (heightMultiple H n hn x) / (n : K)^2) := by
  let f := heightMultiple H n hn
  have nz : (n : K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr npos.ne')
  have onH (x : H) : f (x : G) = n • x := by
    apply Subtype.ext
    change n • (x : G) = ((n • x : H) : G)
    simp
  refine ⟨fun x y => b (f x) (f y) / (n : K)^2, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x y z
      simp only [map_add, hb.1, add_div]
    · intro x y z
      simp only [map_add, hb.2, add_div]
    · intro x y
      exact congrArg (fun t : K => t / (n : K)^2) (hs (f x) (f y))
    · intro x y
      change b (f x) (f y) / (n : K)^2 = b x y
      rw [onH, onH, heightScale b hb, mul_div_cancel_left₀ _ nz]
    · intro x
      exact congrArg (fun t : K => t / (n : K)^2) (hd (f x))
  · rintro B ⟨hB, _, hr, _⟩
    exact heightBilinearUnique H n npos hn b B hB hr

-- Uniqueness of the quadratic extension already follows from the square law
-- for this one multiplier. Biadditive diagonals satisfy it by heightScale.
theorem heightQuadraticUnique (H : AddSubgroup G) (n : ℕ) (npos : 0 < n)
    (hn : ∀ x : G, n • x ∈ H) (q : H → K) (Q : G → K)
    (hr : ∀ x : H, Q x = q x) (hs : ∀ x, Q (n • x) = (n : K)^2 * Q x) :
    Q = fun x => q (heightMultiple H n hn x) / (n : K)^2 := by
  funext x
  apply (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr npos.ne' : (n : K) ≠ 0))).mpr
  rw [← hr]
  change Q x * (n : K)^2 = Q (n • x)
  rw [hs, mul_comm]

end Q484.Height
