import Q484.ExtensionsFull.Relabel
import Q484.ExtensionsFull.Trace
import Q484.Compression.Model
import Q484.Compression.Projection

namespace Q484.TraceNext
open Q484.General Q484.Compression Q484.ExtensionsFull Q484.TraceFull
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix

variable {X Core A Rep L : Type} [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A]
  [Fintype Rep] [DecidableEq Rep] {H m N s : ℕ}

private theorem endpointCap {B : ℝ} (hB : 2 ≤ B) (hdim : (Fintype.card X : ℝ) ≤ B) :
    (Fintype.card X : ℝ)^2 * B * B * B + B ≤ B^10 ∧
    (Fintype.card X : ℝ) * (B * B) ≤ B^10 ∧ B ≤ B^10 := by
  have h1 : 1 ≤ B := by linarith
  have h0 := zero_le_one.trans h1
  refine ⟨?_, ?_, le_self_pow₀ h1 (by decide)⟩
  · calc
      _ ≤ B^2 * B * B * B + B := by gcongr
      _ = B^5 + B := by ring
      _ ≤ B^5 * 2 := by linarith only [le_self_pow₀ h1 (by decide : (5 : ℕ) ≠ 0)]
      _ ≤ B^5 * B := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = B^6 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  · calc
      _ ≤ B * (B * B) := mul_le_mul_of_nonneg_right hdim (by positivity)
      _ = B^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6000 in
theorem chainRawRank (V : L → Matrix X X ℂ)
    (terms : Fin (m*s) × Bool → List (ℂ × List L))
    (corr : Fin (m*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m N s) X ℂ) (input : Matrix X (sliceEndpoint H m N s) ℂ)
    (i : Matrix ((Core × A) × Rep) X ℂ) (p : Matrix X ((Core × A) × Rep) ℂ)
    (hip : p * i = 1) (M : L → A → Matrix Core Core ℂ)
    (B : ℝ) (width : ℕ) (hB : 2 ≤ B) (hdim : (Fintype.card X : ℝ) ≤ B)
    (hv : ∀ t x y, ‖(station V (terms t) + corr t) x y‖ ≤ B)
    (ho : ∀ x y, ‖out x y‖ ≤ B) (hi : ∀ x y, ‖input x y‖ ≤ B)
    (hpBound : ∀ x y, ‖p x y‖ ≤ B) (hiBound : ∀ x y, ‖i x y‖ ≤ B)
    (hcore : ∀ t a x y, ‖station (fun l => M l a) (terms t) x y‖ ≤ B)
    (hwidth : ∀ t, (i * (station V (terms t) + corr t) * p -
      repeatedBlock Rep (Matrix.blockDiagonal
        (fun a => station (fun l => M l a) (terms t)))).rank ≤ width)
    (sample : SliceArray H m N s ℂ) (err : ℝ)
    (he : ∀ a b, ‖sample a b - sliceMatrix (fun t => station V (terms t) + corr t)
      word out input a b‖ ≤ err) :
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep))
      H m N s (Fintype.card A) width (B^10) err sample := by
  let ops := fun t => station V (terms t) + corr t
  let small := fun t a => station (fun l => M l a) (terms t)
  let blocks := fun t k => small t ((Fintype.equivFin A).symm k)
  let P := inclusion (assignedEquiv Core A Rep).toEmbedding
  let left := p * P.transpose
  let right := P * i
  have hletter (t) : ∃ D, right * ops t * left =
      assignedBlocks (repeatedInput Rep (blocks t)) + D ∧ D.rank ≤ width := by
    exact (assigned_letter i p hip (ops t) (small t) width (hwidth t)).2
  choose D hD hrank using hletter
  have h0 : 0 ≤ B := by linarith
  obtain ⟨hbudget,hend,hcap⟩ := endpointCap hB hdim
  obtain ⟨hl,hr⟩ := assigned_bounds i p hiBound hpBound
  have hb (t k x y) : ‖blocks t k x y‖ ≤ B := hcore t _ x y
  have hchange := extended_change_bounds left right ops ops (fun _ => 0) blocks D
    (fun _ => 0) (fun _ => width)
    (fun t => ⟨(add_zero _).symm, fun _ _ => by simp, hD t, hrank t⟩)
    h0 h0 h0 h0 hl hr (fun t x y => by simpa only [add_zero] using hv t x y)
    hb (fun _ => le_rfl) hbudget
  obtain ⟨digits,hd⟩ := pow_unbounded_of_one_lt (B^10) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hblocks,hleft,hright⟩ := endpoint_ranges left right out input
    (chainEnd H m N s) blocks h0 h0 h0 hl hr ho hi hb hend hend hcap le_rfl hd.le
  apply registerModel_raw_budget (Core := Core) (Rep := Rep) (digits := digits)
  refine ⟨fun j b k => (extendLetter blocks j b k)ᵀ, fun j b => (extendLetter D j b)ᵀ,
    (out * left)ᵀ.submatrix id (chainEnd H m N s),
    (right * input)ᵀ.submatrix (chainEnd H m N s) id,
    sliceMatrix ops word out input, hblocks, fun j b => (hchange j b).1,
    fun j b => (hchange j b).2, hright, hleft, he, ?_⟩
  refine matrix_chain ops out input left right (extendLetter blocks) (extendLetter D)
    (padded_retraction _ p i hip) ?_
  intro j b
  simpa only [extendLetter, dif_pos j.isLt] using hD (j, decide (b = 1))

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6000 in
theorem chainRaw (V : L → Matrix X X ℂ)
    (terms : Fin (m*s) × Bool → List (ℂ × List L))
    (corr : Fin (m*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m N s) X ℂ) (input : Matrix X (sliceEndpoint H m N s) ℂ)
    (i : Matrix ((Core × A) × Rep) X ℂ) (p : Matrix X ((Core × A) × Rep) ℂ)
    (hip : p * i = 1) (M : L → A → Matrix Core Core ℂ)
    (B : ℝ) (width : ℕ) (hB : 2 ≤ B) (hdim : (Fintype.card X : ℝ) ≤ B)
    (hv : ∀ t x y, ‖(station V (terms t) + corr t) x y‖ ≤ B)
    (ho : ∀ x y, ‖out x y‖ ≤ B) (hi : ∀ x y, ‖input x y‖ ≤ B)
    (hpBound : ∀ x y, ‖p x y‖ ≤ B) (hiBound : ∀ x y, ‖i x y‖ ≤ B)
    (hcore : ∀ t a x y, ‖station (fun l => M l a) (terms t) x y‖ ≤ B)
    (hwidth : ∀ t, (corr t).rank +
      (((terms t).map fun w => if w.2.isEmpty then
        Fintype.card ((Core × A) × Rep) - Fintype.card X else 0).sum +
       ((terms t).map fun w => (w.2.map fun l =>
         (i * V l * p - repeatedBlock Rep (Matrix.blockDiagonal (M l))).rank).sum).sum) ≤ width)
    (sample : SliceArray H m N s ℂ) (err : ℝ)
    (he : ∀ a b, ‖sample a b - sliceMatrix (fun t => station V (terms t) + corr t)
      word out input a b‖ ≤ err) :
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep))
      H m N s (Fintype.card A) width (B^10) err sample := by
  refine chainRawRank V terms corr out input i p hip M B width hB hdim hv ho hi hpBound
    hiBound hcore ?_ sample err he
  intro t
  have hr := station_compression i p hip V M (terms t) (corr t)
  rw [rank_projection_sub_one i p hip] at hr
  exact hr.trans (hwidth t)

#print axioms chainRaw
end Q484.TraceNext
