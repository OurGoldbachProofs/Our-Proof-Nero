import Q484.MixedFull.PhysicalColumn
import Q484.MixedFull.ReplacePacket

namespace Q484.Mixed
open Q484.Smooth Q484.Local MvPolynomial
variable {K F L V Ω P G : Type} [Field K] [Field F] [NormedField L]
  [Algebra K F] [Algebra K L] [DecidableEq G] {d J : ℕ}

local notation "Idx" => JetIndex d J × G

theorem physical_packet_bounds (hJ : 0 < J) (places : Finset P)
    (σ : ↥places → F →ₐ[K] L) (π : ↥places → Equiv.Perm Idx)
    (packets : Ω → Matrix Idx Idx (MvPolynomial V F))
    (single : Ω → Matrix Idx Idx F) (point : ∀ v, V → closureField (σ v))
    (original : ↥places → Ω → Matrix Idx Idx L)
    (horig : ∀ v u, (single u).map (σ v) = original v u)
    {n : ℕ} {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (packet : ∃ M : ∀ v, Ω → Matrix Idx Idx (closureField (σ v)),
      (∀ v u, (M v u).map (closureField (σ v)).val = original v u) ∧
      ∀ v u i j, (packets u i j).totalDegree ≤ n ∧
        ‖(M v u - ((waveShear (π v) (packets u)).map
          (MvPolynomial.map (closureFieldMap (σ v)).toRingHom)).map (eval (point v))) i j‖ ≤ δ ∧
        ‖M v u i j‖ ≤ B) :
    let left := fun u => physicalize hJ (single u)
    let poly := fun v u => physicalize hJ (packetReplacement places π packets v u)
    let embed := fun v => (closureFieldMap (σ v)).toRingHom
    (∀ v ∈ places, ∀ u i j, (poly v u i j).totalDegree ≤ n) ∧
    (∀ v u i j, ‖embed v (left u i j)‖ ≤ B) ∧
    ∀ v u i j, ‖embed v (left u i j) -
      eval (point v) (MvPolynomial.map (embed v) (poly v.val u i j))‖ ≤ δ := by
  intro left poly embed
  obtain ⟨hd,hs,he⟩ := packetReplacement_bounds places σ π packets single point original horig packet
  have h (v : ↥places) (u : Ω) := physicalize_packet hJ (single u)
    (packetReplacement places π packets v.val u) (embed v) (point v) n hB hδ
    (hd v.val v.property u) (hs v u) (he v u)
  exact ⟨fun v hv u => (h ⟨v,hv⟩ u).1, fun v u => (h v u).2.1, fun v u => (h v u).2.2⟩

end Q484.Mixed
