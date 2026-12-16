import Q484.Readout.JetClears

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

variable {F : Type} [Field F] {d : ℕ}

noncomputable def affineJet (x : F) (i : Fin d) (k : Fin d → ℕ) : F :=
  if k = 0 then x else if k = Pi.single i 1 then 1 else 0

theorem affineJet_hasSum (x : F) (i : Fin d) (σ : F →+* ℂ) (z : Fin d → ℂ) :
    HasSum (fun k => σ (affineJet x i k) * ∏ j, z j ^ k j) (σ x + z i) := by
  have hn : (Pi.single i 1 : Fin d → ℕ) ≠ 0 := by
    intro h
    simpa using congrFun h i
  have hp : (∏ j, z j ^ (Pi.single i 1 : Fin d → ℕ) j) = z i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  refine ((hasSum_ite_eq (0 : Fin d → ℕ) (σ x)).add
    (hasSum_ite_eq (Pi.single i 1 : Fin d → ℕ) (z i))).congr_fun ?_
  intro k
  by_cases h : k = 0
  · subst k
    simp [affineJet, hn, Ne.symm hn]
  by_cases hk : k = Pi.single i 1
  · subst k
    simp [affineJet, hn, Ne.symm hn, hp]
  · simp [affineJet, h, Ne.symm h, hk, Ne.symm hk]

theorem affineJet_clears [NumberField F] {I : Ideal (𝓞 F)} {x : F}
    (J : Ideal (𝓞 F)) (B : ℕ) (i : Fin d) (hx : IdealClears I x) :
    JetClears I J 1 B (affineJet x i) := by
  intro k _
  by_cases h : k = 0
  · subst k
    simpa [affineJet, factorialIdeal_zero] using hx
  intro a _
  simp only [affineJet, h, ↓reduceIte]
  by_cases hk : k = Pi.single i 1
  · exact ⟨a, by simp [hk]⟩
  · exact ⟨0, by simp [hk]⟩

end Q484.Readout

