import Q484.TraceNext.Station
import Q484.Compression.BoxEntry
import Q484.Compression.BoxMode

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem localMain {T : Type} (terms : T → List (ℂ × List Ξ)) (r n : ℕ)
    (P b Y : ℝ) (hP : 0 ≤ P) (hb : 2 ≤ b)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ n)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ b)
    (hright : (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ) * ((n : ℝ) * P)))) ^ J ≤ b)
    (hd : (Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) : ℝ) ≤ b)
    (ht : ∀ t, ((terms t).length : ℝ) ≤ b)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hw : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ b)
    (hy : b^(2*r+4) ≤ Y) :
    ∀ t a i j, ‖station (fun l => u.M l a) (terms t) i j‖ ≤ Y := by
  intro t a i j
  have hM : ∀ l x y, ‖u.M l a x y‖ ≤ b := by
    intro l x y
    cases h : u.letter l with
    | inl L => exact u.M_inl_bound l L h b (hleft l L h) a x y
    | inr mask => exact (u.M_bound n P hP hoff hp hs l mask h a x y).trans hright
  have h0 : 0 ≤ b := by linarith
  have h := stationBound (fun l => u.M l a) (terms t) 0 b r hb hd
    (ht t) (hlen t) (hw t) hM (fun _ _ => by simpa using h0) i j
  rw [add_zero] at h
  exact h.trans hy

end Q484.TraceNext
