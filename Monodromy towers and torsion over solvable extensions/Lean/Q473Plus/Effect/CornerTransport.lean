import Q473Plus.Effect.Isogeny
import Q473Plus.Effect.CornerEvaluation

namespace Q473Plus.Effect.CornerTransport

open Matrix Isogeny

variable {R : Type*} [Ring R] {r : ℕ} {e f : R}

/-- Coordinates of a right ideal, with the encoding extended to the
ambient ring by the projection. -/
structure Coordinates (e : R) (r : ℕ) where
  encode : R →+ (Fin r → ℤ)
  decode : (Fin r → ℤ) →+ R
  roundtrip : ∀ v, encode (decode v) = v
  project : ∀ a, decode (encode a) = e * a
  action : R → Matrix (Fin r) (Fin r) ℤ
  right : ∀ v b, decode (action b *ᵥ v) = decode v * b

variable (E : Coordinates e r) (F : Coordinates f r)

theorem fixed (v : Fin r → ℤ) : e * E.decode v = E.decode v := by
  rw [← E.project, E.roundtrip]

theorem encode_right (a b : R) : E.encode (a * b) = E.action b *ᵥ E.encode a := by
  rw [← E.roundtrip (E.action b *ᵥ E.encode a), E.right, E.project, mul_assoc,
    ← E.project, E.roundtrip]

def transfer (X : Matrix (Fin r) (Fin r) ℤ) (a : R) : R :=
  F.decode (X *ᵥ E.encode a)

theorem transfer_right (X : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i, X * E.action i = F.action i * X) (a b : R) :
    transfer E F X (a * b) = transfer E F X a * b := by
  unfold transfer
  rw [encode_right, mulVec_mulVec, h, ← mulVec_mulVec, F.right]

theorem transfer_source (X : Matrix (Fin r) (Fin r) ℤ) (a : R) :
    transfer E F X (e * a) = transfer E F X a := by
  unfold transfer
  rw [← E.project, E.roundtrip]

theorem transfer_comp (X Y : Matrix (Fin r) (Fin r) ℤ) (n : ℕ)
    (h : Y * X = n • (1 : Matrix (Fin r) (Fin r) ℤ)) (a : R) :
    transfer F E Y (transfer E F X a) = n • (e * a) := by
  unfold transfer
  rw [F.roundtrip, mulVec_mulVec, h, smul_mulVec, one_mulVec, map_nsmul, E.project]

theorem bounded_corner (he : e * e = e) (hf : f * f = f)
    {m : ℕ} (T : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i k, T k * E.action i = F.action i * T k)
    (v : Fin m → ℤ) (hv : (linearCombination T v).det ≠ 0) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ determinantBound T ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  obtain ⟨a, X, Y, ha, hb, hx, hy, hxy, hyx⟩ := bounded_pair E.action F.action T h v hv
  obtain ⟨u, hu⟩ := CornerEvaluation.evaluate e f (transfer E F X)
    (transfer_right E F X hx) (transfer_source E F X) (fun _ => fixed F _)
  obtain ⟨w, hw⟩ := CornerEvaluation.evaluate f e (transfer F E Y)
    (transfer_right F E Y hy) (transfer_source F E Y) (fun _ => fixed E _)
  refine ⟨a, transfer E F X e, transfer F E Y f, ha, hb, hu, hw, ?_, ?_⟩
  · rw [← w, transfer_comp E F X Y a hyx, he]
  · rw [← u, transfer_comp F E Y X a hxy, hf]

end Q473Plus.Effect.CornerTransport
