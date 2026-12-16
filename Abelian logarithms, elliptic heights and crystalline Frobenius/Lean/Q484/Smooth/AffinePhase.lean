import Mathlib

namespace Q484.Smooth

theorem affinePhase {k : ℕ} {E V : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (f : MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => E) V)
    (b g : Fin k → E) (x : Fin k → ℂ) :
    f (fun i => x i • g i + b i) =
      ∑ c : Finset (Fin k), (∏ j ∈ c, x j) •
        f (fun i => if i ∈ c then g i else b i) := by
  refine (f.map_add_univ (fun i => x i • g i) b).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  let a := fun i => if i ∈ c then x i else 1
  have hp : ∏ i, a i = ∏ j ∈ c, x j := by
    unfold a
    rw [← Finset.prod_filter]
    have he : Finset.univ.filter (fun i => i ∈ c) = c := by ext; simp
    rw [he]
  have hs := f.map_smul_univ a (fun i => if i ∈ c then g i else b i)
  simp only [RingHom.id_apply] at hs
  rw [← hp, ← hs]
  congr 1
  funext i
  by_cases hi : i ∈ c <;> simp [a, hi]

end Q484.Smooth
