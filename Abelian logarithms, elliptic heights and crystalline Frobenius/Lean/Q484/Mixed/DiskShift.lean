import Q484.Readout.Residue

namespace Q484.Mixed
open Q484.Readout

variable {G H D I : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]
  {N : ℕ}

/-- A common shift of the residue labels takes the marked division
point to the exponential lift on the receiving disk. -/
theorem disk_shift (embed : G →+ H) (Q : G) (label : (I → ZMod N) →+ G)
    (full : ∀ z : H, N • z = 0 → ∃ v, embed (label v) = z)
    (exp : D →+ H) (d : D) (same : N • embed Q = exp (N • d)) :
    ∃ v : I → ZMod N, ∀ (x : ℕ) (w : I → ZMod N),
      embed (x • Q + label w) = exp (x • d) + embed (label (w + x • v)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (S : I → I → ZMod N),
        residueRow hd x (w + x • v) S =
          coordinateShear (fun i => ZMod.castHom hd (ZMod ℓ) (v i))
            (residueRow hd x w S) := by
  obtain ⟨v, hv⟩ := full (embed Q - exp d) (by rw [smul_sub, same, map_nsmul, sub_self])
  refine ⟨v, fun x w => ⟨?_, ?_⟩⟩
  · simp only [map_add, map_nsmul, hv, smul_sub]
    abel
  · intro ℓ _ hd S
    exact residueRow_shear hd rfl x w S

end Q484.Mixed
