import Q484.MovingCompare.JetShiftWord
import Q484.MovingCompare.RightSplit
import Q484.Compression.ProductBounds

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


variable {Ξ : Type}
variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

private theorem sum_padding (f h : Ξ → ℕ) (n : ℕ) (hb : ∀ a, f a ≤ h a + n)
    (w : List Ξ) : (w.map f).sum ≤ (w.map h).sum + w.length * n := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have := hb a
    omega

def ShiftWord.correct (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)
    (R : Matrix X X K) {c length : ℕ} (hr : (1-R).rank ≤ c)
    (hlen : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) :
    ShiftWord τ g x (fun a => Z a * R) digits bits r B₀ T R₀ precision k d := by
  let φ := (orbitEmbedding τ g).toRingHom
  have h (a : Ξ) : ∃ L : Matrix X X ℂ,
      (Z a * R).map φ = (Z a).map φ - v.ε a - v.error a + L + v.ε a ∧
      L.rank ≤ (v.error a).rank + c :=
    right_split_one_sub (Z a) R φ (core := (Z a).map φ - v.ε a - v.error a)
      (error := v.error a) (ε := v.ε a) (by abel) hr
  let L := fun a => (h a).choose
  refine { v with
    error := L
    q := v.q + length * c
    split := ?_
    hmodel := ?_ }
  · intro t z hz a ha
    obtain ⟨he,hb⟩ := v.split t z hz a ha
    have hh : (Z a).map φ - v.ε a - v.error a = v.core a := by
      change (Z a).map (orbitEmbedding τ g) - v.ε a - v.error a = v.core a
      rw [he]
      abel
    exact ⟨(h a).choose_spec.1.trans (congrArg (fun Y => Y + L a + v.ε a) hh),hb⟩
  · intro t z hz
    exact (sum_padding (fun a => (L a).rank) (fun a => (v.error a).rank) c
      (fun a => (h a).choose_spec.2) (digits t z)).trans
      (Nat.add_le_add (v.hmodel t z hz) (Nat.mul_le_mul_right c (hlen t z hz)))

end
end Q484.MovingCompare
