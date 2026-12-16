import Q484.Smooth.BlockTranslate
import Q484.Smooth.CharacterWord

namespace Q484.Smooth
variable {R Y V : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  [AddCommGroup V] [Module ℂ V] {N : ℕ} [NeZero N]

def subsetShift (v : R → ℤ) (s : Finset R) : R → ℤ := s.piecewise v 0

noncomputable def signedPhase (g : (R → ℂ) → V) (s : Finset R) (x : R → ℤ) : V :=
  (-1 : ℂ) ^ (Fintype.card R - s.card) • g (fun i => (x i : ℂ))

set_option maxHeartbeats 800000 in
theorem mixedTranslate (v : R → ℤ)
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : R => ℂ) V)
    (g : R → (R → ℂ) → V)
    (hg : ∀ i, ∀ y z : R → ℂ, (∀ j, j ≠ i → y j = z j) → g i y = g i z)
    (T : V → Matrix Y Y ℂ) (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b) :
    let p := signedPhase (fun x => f x + ∑ i, g i x)
    ((Finset.univ.toList.map (fun s : Finset R => shiftBlock N (subsetShift v s)
      (fun i => T (p s (fun r => (i r).val))))).prod -
      Matrix.blockDiagonal (fun _ : R → Fin N => T (f (fun i => (v i : ℂ))))).rank * N ≤
      Fintype.card (Y × (R → Fin N)) *
        ∑ s : Finset R, ∑ r, (subsetShift v s r).natAbs := by
  intro p
  have h (x : R → ℤ) : (Finset.univ.toList.map
      (fun s : Finset R => p s (x + subsetShift v s))).sum = f (fun i => (v i : ℂ)) := by
    let a : R → ℂ := fun i => (x i : ℂ)
    let b : R → ℂ := fun i => (v i : ℂ)
    have he (s : Finset R) : (fun i => ((x + subsetShift v s) i : ℂ)) =
        s.piecewise (a + b) a := by
      funext i
      by_cases hi : i ∈ s <;> simp [subsetShift,hi,a,b]
    rw [Finset.sum_map_toList]
    simp only [p,signedPhase,he,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
    rw [character_mixed_sum f a b, Finset.sum_comm]
    simp only [fun i => character_mixed_missing (g i) i (hg i) a b, Finset.sum_const_zero, add_zero]
    rfl
  simpa only [Finset.toList_toFinset] using
    blockTranslate (N := N) Finset.univ.toList (subsetShift v) p T ht ha _ h

end Q484.Smooth
