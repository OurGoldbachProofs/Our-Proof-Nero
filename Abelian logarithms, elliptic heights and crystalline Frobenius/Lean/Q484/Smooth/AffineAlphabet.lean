import Q484.Smooth.AffinePhase
import Q484.Smooth.SelectionWord

namespace Q484.Smooth

variable {k : ℕ} {E V : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V]
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => E) V)
    (b g : Fin k → E)

noncomputable def affineCoefficient
    (c : ↥(Finset.univ : Finset (Finset (Fin k)))) : V :=
  f (fun i => if i ∈ c.val then g i else b i)

theorem affineCoefficient_full :
    affineCoefficient f b g ⟨Finset.univ, Finset.mem_univ _⟩ = f g := by
  simp [affineCoefficient]

theorem affineCoefficient_sum (x : Fin k → ℂ) :
    (∑ c : ↥(Finset.univ : Finset (Finset (Fin k))),
      (∏ j ∈ c.val, x j) • affineCoefficient f b g c) =
      f (fun i => x i • g i + b i) := by
  rw [affinePhase f b g x]
  let e : ↥(Finset.univ : Finset (Finset (Fin k))) ≃ Finset (Fin k) :=
    ⟨Subtype.val, fun s => ⟨s, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e
    _ _ (fun _ => rfl)

theorem affineAlphabet {Y : Type*} [DecidableEq Y] [Fintype Y]
    (N : ℕ) [NeZero N] (T : V → Matrix Y Y ℂ) :
    selectionAlphabet N Finset.univ (affineCoefficient f b g) T =
      blockAlphabet N (fun s : Finset (Fin k) => fun i =>
        T (signedPhase (fun x => f (fun j => x j • g j + b j)) s
          (fun r => (i r).val))) := by
  unfold selectionAlphabet
  simp only [affineCoefficient_sum]

end Q484.Smooth

