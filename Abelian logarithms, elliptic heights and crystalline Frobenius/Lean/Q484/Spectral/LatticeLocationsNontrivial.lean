import Q484.Spectral.LatticeLocations

namespace Q484.Spectral

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)

theorem latticeLocation_injective (o : Fin r → Fin R) :
    Function.Injective (latticeLocation P o) := by
  intro i j he
  by_contra hn
  have h : checkAt i o i = checkAt j o i := congrFun (congrArg Subtype.val he) i
  simp [checkAt, hn] at h

theorem latticeLocations_nontrivial [Nontrivial (Fin r)] (hR : 0 < R) :
    Nontrivial ↥(latticeLocations P) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin r)
  exact ⟨_, _, (latticeLocation_injective P (fun _ => ⟨0,hR⟩)).ne hij⟩

end Q484.Spectral
