import Q484.Compression.Model

namespace Q484.Compression
open Q484.Tensor

variable {X H A I L S E : Type*}
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- One correction per station (including its bit), common to all output
slices. The endpoint matrices may be rectangular. -/
theorem compress_chain
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : S → List (ℂ × List L)) (C : S → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ) :
    ∃ D : S → Matrix ((H × A) × I) ((H × A) × I) ℂ,
    (∀ s, (D s).rank ≤ (C s).rank +
      (((terms s).map fun t => if t.2.isEmpty then (i * p - 1).rank else 0).sum +
        ((terms s).map fun t => (t.2.map fun l =>
          (i * B l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum)) ∧
    ∀ w : List S,
      out * p * (w.map fun s => repeatedBlock I (Matrix.blockDiagonal
        (fun a => station (fun l => M l a) (terms s))) + D s).prod * (i * input) =
      out * (w.map fun s => station B (terms s) + C s).prod * input := by
  refine ⟨fun s => i * (station B (terms s) + C s) * p - repeatedBlock I
    (Matrix.blockDiagonal (fun a => station (fun l => M l a) (terms s))),
    fun s => station_compression i p hp B M (terms s) (C s), ?_⟩
  intro w
  have cancel (U V : Matrix ((H × A) × I) ((H × A) × I) ℂ) :
      U + (V - U) = V := by rw [add_comm, sub_add_cancel]
  simp only [cancel]
  exact padded_chain i p hp (fun s => station B (terms s) + C s) w out input

end Q484.Compression
