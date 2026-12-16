import Q484.Mixed.WaveTransport

namespace Q484.Mixed
open Q484.Local MvPolynomial

variable {K F L I V Ω P : Type} [Field K] [Field F] [NormedField L]
  [Algebra K F] [Algebra K L]

open scoped Classical in
noncomputable def packetReplacement (places : Finset P)
    (π : ↥places → Equiv.Perm I) (packets : Ω → Matrix I I (MvPolynomial V F))
    (v : P) (u : Ω) : Matrix I I (MvPolynomial V F) :=
  if h : v ∈ places then waveShear (π ⟨v,h⟩) (packets u) else 0

theorem packetReplacement_apply (places : Finset P)
    (π : ↥places → Equiv.Perm I) (packets : Ω → Matrix I I (MvPolynomial V F))
    (v : ↥places) (u : Ω) :
    packetReplacement places π packets v.val u = waveShear (π v) (packets u) := by
  unfold packetReplacement
  rw [dite_eq_left v.property]

theorem packetReplacement_bounds (places : Finset P)
    (σ : ↥places → F →ₐ[K] L) (π : ↥places → Equiv.Perm I)
    (packets : Ω → Matrix I I (MvPolynomial V F))
    (single : Ω → Matrix I I F) (point : ∀ v, V → closureField (σ v))
    (original : ↥places → Ω → Matrix I I L)
    (horig : ∀ v u, (single u).map (σ v) = original v u)
    {n : ℕ} {δ B : ℝ}
    (packet : ∃ M : ∀ v, Ω → Matrix I I (closureField (σ v)),
      (∀ v u, (M v u).map (closureField (σ v)).val = original v u) ∧
      ∀ v u i j, (packets u i j).totalDegree ≤ n ∧
        ‖(M v u - ((waveShear (π v) (packets u)).map
          (MvPolynomial.map (closureFieldMap (σ v)).toRingHom)).map (eval (point v))) i j‖ ≤ δ ∧
        ‖M v u i j‖ ≤ B) :
    let raw := packetReplacement places π packets
    let embed := fun v => (closureFieldMap (σ v)).toRingHom
    (∀ v ∈ places, ∀ u i j, (raw v u i j).totalDegree ≤ n) ∧
    (∀ v u i j, ‖embed v (single u i j)‖ ≤ B) ∧
    ∀ v u i j, ‖embed v (single u i j) -
      eval (point v) (MvPolynomial.map (embed v) (raw v.val u i j))‖ ≤ δ := by
  intro raw embed
  obtain ⟨M, ho, hb⟩ := packet
  have hm (v : ↥places) (u : Ω) (i j : I) : embed v (single u i j) = M v u i j := by
    apply (closureField (σ v)).val.injective
    exact congrArg (fun A : Matrix I I L => A i j) ((horig v u).trans (ho v u).symm)
  refine ⟨?_, fun v u i j => ?_, fun v u i j => ?_⟩
  · intro v hv u i j
    let w : ↥places := ⟨v,hv⟩
    change (packetReplacement places π packets w.val u i j).totalDegree ≤ n
    rw [packetReplacement_apply]
    exact (hb w u (π w i) (π w j)).1
  · rw [hm]
    exact (hb v u i j).2.2
  · rw [hm]
    unfold raw
    rw [packetReplacement_apply]
    exact (hb v u i j).2.1

end Q484.Mixed
