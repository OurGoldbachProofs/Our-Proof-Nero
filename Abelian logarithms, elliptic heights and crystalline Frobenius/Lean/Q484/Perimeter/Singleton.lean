import Q484.Perimeter.AlphabetMono

namespace Q484.Perimeter.Scalar
open scoped Classical

/-- With one retained site every configuration is constant on the support. -/
theorem diagonal_singleton {𝕜 S : Type} [Field 𝕜] [Fintype S]
    (P : OrdinarySystem 𝕜 S) (I : Set S) (hn : I.Nonempty) (hs : I.Subsingleton)
    (D : Type) [Fintype D] [Nonempty D] :
    P.value (fun i => i ∈ I → D) (fullDiagonal I D) = 1 := by
  refine le_antisymm ?_ (diagonal_one_le P I D)
  obtain ⟨k, hk⟩ := hn
  have he : fullDiagonal (𝕜 := 𝕜) I D = fun _ => (1 : 𝕜) := by
    funext x
    unfold fullDiagonal
    refine ite_eq_left ⟨x k hk, ?_⟩
    intro i hi
    obtain rfl := hs hi hk
    rfl
  rw [he]
  have hp := P.pullback_le (D := fun i => i ∈ I → D) (E := fun _ => Unit)
    (fun _ _ => ()) (fun _ => (1 : 𝕜))
  rw [P.unit 1 one_ne_zero] at hp
  exact hp

end Q484.Perimeter.Scalar
