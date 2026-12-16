import Mathlib

namespace Q484.JointCrystal

variable {A E L G J K : Type*} [AddCommGroup A] [AddCommGroup E] [AddCommGroup L]
    [AddCommGroup G] [Field K]
    (s : A →+ E) (e : L →+ E) (i : (J → Additive Kˣ) →+ E)
    (c : E → J → K) (H : A → L → J → K)
    (he : ∀ a, a ≠ 0 → ∀ z t j, c (s a + e z + i t) j =
      c (s a + e z) j * ((t j).toMul : K))
    (hc : ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = H a z j)

include he hc in
theorem curveBoxShiftUnit (p : E →+ G) (hex : ∀ y, p y = 0 ↔ ∃ t, i t = y)
    (nz : ∀ a, a ≠ 0 → ∀ z j, H a z j ≠ 0)
    (P : E) (z : L) (hp : p P = p (e z)) :
    ∃ u : J → Additive Kˣ, P = e z + i u ∧
      ∀ a, a ≠ 0 → ∀ j, ((u j).toMul : K) = c (s a + P) j / H a z j := by
  obtain ⟨u,hu⟩ := (hex (P - e z)).mp (by rw [map_sub,hp,sub_self])
  have h : P = e z + i u := by rw [hu]; abel
  refine ⟨u,h,?_⟩
  intro a ha j
  rw [h,← add_assoc,he a ha,hc a ha,eq_div_iff (nz a ha z j),mul_comm]

include he hc in
theorem curveBoxShiftRows (P : E) (z : L) (u : J → Additive Kˣ) (hP : P = e z + i u)
    (N n : ℕ) (r : J → Additive Kˣ) (l : L)
    (hr : N • r = n • u) (hl : N • l = n • z) :
    let R := e l + i r
    N • R = n • P ∧ ∀ a, a ≠ 0 → ∀ (μ : J → Additive Kˣ) (k : ℕ) j,
      c (s a + i μ + k • R) j =
        ((μ j).toMul : K) * ((r j).toMul : K)^k * H a (k • l) j := by
  intro R
  constructor
  · unfold R
    rw [hP,smul_add,smul_add,← map_nsmul,← map_nsmul,hl,hr,map_nsmul,map_nsmul]
  · intro a ha μ k j
    have h : s a + i μ + k • R = s a + e (k • l) + i (μ + k • r) := by
      unfold R
      rw [smul_add,map_add,map_nsmul,map_nsmul]
      abel
    rw [h,he a ha,hc a ha]
    change H a (k • l) j * (((μ j).toMul * (r j).toMul ^ k : Kˣ) : K) = _
    rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_comm]

end Q484.JointCrystal
