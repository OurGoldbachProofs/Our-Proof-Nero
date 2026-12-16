import Q484.JointCrystal.KernelMany
import Q484.Crystal.Reading

namespace Q484.CrystalFull
open Q484.Crystal Q484.JointCrystal MvPolynomial

abbrev Frame (R : Type) := Matrix (Fin 2) (Fin 2) R

variable {σ : Type} [Fintype σ]

/-- The CM pair is unchanged. Each movable pair can be changed separately
by a word in the two elementary unipotent groups. -/
theorem many_orbit {R : Type} [Field R] [DecidableEq σ]
    (W : Set (σ → Frame R)) (F : Frame R)
    (initial : (fun _ => F) ∈ W)
    (step : ∀ A ∈ W, ∀ i : σ, ∀ z : Fin 5 → R,
      Function.update A i (A i * fiveShears z) ∈ W)
    (B : σ → Frame R) (det : ∀ i, (B i).det = 1) :
    (fun i => F * B i) ∈ W := by
  have patch (s : Finset σ) : (fun i => if i ∈ s then F * B i else F) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simpa using initial
    | @insert i s hi ih =>
      obtain ⟨z,hz⟩ := fiveShears_surj _ (det i)
      have h := step _ ih i z
      rw [hz, if_neg hi] at h
      convert h using 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj, Function.update_of_ne]
  simpa using patch Finset.univ

/-- The functional on the stopped subspace is the homogeneous reading with
the same fixed pair for every factor. Only rational tests are required. -/
theorem many_free_of_stopping [DecidableEq σ]
    {K : Type} [Field K] [CharZero K]
    (L : Type) [Field L] [CharZero L] [Algebra L K]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (B : σ → Frame K)
    (stop : ∀ p : MvPolynomial (Empty ⊕ (σ × (Fin 2 × Fin 2))) ℚ,
      aeval (manyEntries Empty.elim B) p = 0 →
      ∃ (F : Frame ℂ) (h : ℕ) (W : Set (σ → Frame ℂ)),
        F.det ≠ 0 ∧ (fun _ => F) ∈ W ∧
        (∀ A ∈ W, ∀ i : σ, ∀ z : Fin 5 → ℂ,
          Function.update A i (A i * fiveShears z) ∈ W) ∧
        ∀ A ∈ W, F.det ^ h *
          aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p = 0) :
    AlgebraicIndependent L (freeEntries Empty.elim B) := by
  apply many_independent L
  intro p n z hn hp
  obtain ⟨F,h,W,hF,hI,hstep,hzero⟩ := stop p hp
  let T : σ → Frame ℂ := fun i => fiveShears (fun j => (z i j : ℂ))
  have hw := many_orbit W F hI hstep T (fun i => fiveShears_det _)
  have hz := hzero _ hw
  have he : (fun i => F⁻¹ * (F * T i)) = T :=
    funext fun i => readingFrame F (T i) hF
  rw [he] at hz
  have hempty : (fun i => (n i : ℂ)) = (Empty.elim : Empty → ℂ) :=
    funext fun i => i.elim
  rw [hempty] at hn
  exact hn ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hF))

end Q484.CrystalFull
