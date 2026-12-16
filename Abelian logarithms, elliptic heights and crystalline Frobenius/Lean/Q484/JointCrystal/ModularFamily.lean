import Q484.JointCrystal.Modular
import Q484.JointCrystal.Intersection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping
variable {ι κ H : Type} [Fintype (Col ι κ)] {k : ℕ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Uniform over all stopping spaces and their equations. Only the degree,
the number of letters and the finite shear tests enter the two constants. -/
theorem modular_family (ι κ H : Type) [Fintype (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ) (s : Finset (Fin 5 → ℤ)) :
    ∃ c d : ℕ, ∀ (F : Set (FrameWord ι κ k → ℤ)) (b : ℕ)
      (P : FrameTensor ι κ k →L[ℂ] H)
      (S : Finset ℕ),
      LinearMap.ker P.toLinearMap = pureSpace ℂ ι κ k →
      (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^b) →
      (∀ p ∈ S, Nat.Prime p) →
      (∀ p ∈ S, ∀ [Fact p.Prime], ∀ a ∈ s, pureLift F p a) →
      c*b+d < S.card →
      Nonempty (ManyTests (equationSpace ℂ F) P s) := by
  let r := Fintype.card (FrameWord ι κ k)
  have hr : Fintype.card (FrameWord ι κ k) ≤ 2^r := (Nat.lt_two_pow_self (n := r)).le
  obtain ⟨C,ht⟩ := finiteShearBits ι κ k s
  refine ⟨2*r+1,2*r*r+2*r+1+C,?_⟩
  intro F b P S hP hf hp hact hs
  have ha : ∀ l i, |pureSystem F l i| ≤ (2:ℤ)^b := by
    intro l i
    rw [← Int.natCast_natAbs]
    exact_mod_cast pureSystem_size F b hf l i
  obtain ⟨z,v,hz,hm,hv,h⟩ := matrix_intersection_size (pureSystem F) b r hr ha
  refine modular_of_minor F P hP s S hp hact z hz v h b ((r+b)*r+1) C ((r+b)*r) r
    hf ?_ ht hr hm ?_
  · intro j i
    have hj := hv j i
    rw [← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  · rwa [show (r+b)*r + (2*r+b+((r+b)*r+1)+C) =
      (2*r+1)*b+(2*r*r+2*r+1+C) by ring]

end Q484.JointCrystal
