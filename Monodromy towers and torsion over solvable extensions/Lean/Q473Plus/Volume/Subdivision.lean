import Q473Plus.Volume.Primitive
import Q473Plus.Volume.ToricCenter

namespace Q473Plus.Volume.Cartier

open MvPolynomial
open scoped Classical

variable {r d k : ℕ} {G : Type} [Group G]
    (L : AddSubgroup (Fin r → ℤ)) [Finite ((Fin r → ℤ) ⧸ L)]
    (v : Fin r → ℕ) (T : G)

/-- Local matrix of a refinement relative to the extracted coordinates.
The distinguished column lies on the extracted ray. -/
structure RefinedCone (k d : ℕ) where
  a : Fin d
  b : Fin k
  w : Fin k → Fin d → ℕ
  lift : Fin r → Fin k → ℕ
  ray : ∀ i, lift i b = v i
  diagonal : w b a = windingIndex L v
  off : ∀ i, i ≠ b → w i a = 0

namespace RefinedCone
variable {L v} (U : RefinedCone L v k d)

def matrix (i : Fin r) (j : Fin d) : ℕ := ∑ h, U.lift i h * U.w h j

theorem column (i : Fin r) : U.matrix i U.a = windingIndex L v * v i := by
  unfold matrix
  rw [Finset.sum_eq_single U.b, U.diagonal, U.ray, mul_comm]
  · intro h _ hh
    rw [U.off h hh, mul_zero]
  · simp

theorem center (i : Fin k) : X i ∈ toricCenter U.w U.a ↔ i = U.b := by
  rw [X_mem_toricCenter_iff]
  by_cases hi : i = U.b
  · rw [hi, U.diagonal]
    exact iff_of_true (windingIndex_pos L v) rfl
  · rw [U.off i hi]
    simp [hi]

variable {m n p : ℕ} {ε : ℚ} (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * (primitiveRay L v T).length < 1 ∧
      (primitiveRay L v T).finiteRay then 1 / (primitiveRay L v T).order else 0))

noncomputable def patch (residual : MvPolynomial (Fin d) ℂ) :
    ToricPatch (primitiveRay L v T) m ε (MvPolynomial (Fin d) ℂ) where
  r := r
  d := d
  a := U.a
  z := X
  w := U.matrix
  u := fun _ => 1
  v := v
  e := windingIndex L v
  column := U.column
  hlen := rfl
  he := rfl
  n := n
  p := p
  hn := hn
  hp := hp
  other := ∏ j ∈ Finset.univ.erase U.a, X j ^ U.w U.b j
  residual := residual

theorem extracted_eq (residual : MvPolynomial (Fin d) ℂ) :
    toricMap U.w X (fun _ => 1) (X U.b) = (U.patch T hn hp residual).extracted := by
  rw [toricMap_X, toric_factor U.w X (fun _ => 1) U.a U.b, one_mul, U.diagonal]
  rfl

end RefinedCone
end Q473Plus.Volume.Cartier
