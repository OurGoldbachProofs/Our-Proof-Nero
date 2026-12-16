import Q484.TraceNext.RealLossEnvelope
import Q484.TraceNext.Node
import Q484.TraceNext.EnvelopeScale
import Q484.TraceNext.OrdinaryLoss
import Q484.TraceNext.StrongLoss

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Q484.TraceFull Q484.ExtensionsFull Real Filter Asymptotics
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def AtNode (b k len level : ℕ) (D : ℝ) (e : ℕ) (η β E a C initial : ℝ)
    (target : Option ℝ) {H m N s : ℕ} (sample : SliceArray H m N s ℂ) : Prop :=
  let R := smoothR level
  let P := (level:ℝ)*D^(2*a)
  let W := stationWeight R initial
  let y := C * (level:ℝ)^e * (2:ℝ)^(-2*(level:ℝ)^3)
  match target with
  | none => Node b k len level (⌊D⌋₊:ℝ) η β E level W ((2:ℝ)^(-2*P)) y ((2:ℝ)^(-P*R)) sample
  | some r =>
    let x := (2:ℝ)^(-(P*R^(max (E+3) r + 2 + 1)))
    Node b k len level (⌊D⌋₊:ℝ) η β E P W x y x sample

def AtAccuracy (U level : ℕ) (slack fraction gain P R : ℝ)
    (target : Option ℝ) {H m N s : ℕ} (sample : SliceArray H m N s ℂ) : Prop :=
  Compressed U level slack fraction gain
    (match target with
    | none => (2:ℝ)^(-P)
    | some r => (2:ℝ)^(-(P*R^r))) sample

/-- Both precisions use the same size functions and the same polynomial
exponent for every entry of the compressed representation. -/
theorem uniformCompression {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    (b len e : ℕ) (β E C : ℝ) (hE : 0 ≤ E) (hc : 0 ≤ C)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) :
    ∃ δ f g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) ∧
      (∀ c : ℝ, 0 < c → f =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ target : Option ℝ, ∀ᶠ i in atTop, ∀ {H m N s : ℕ} (sample : SliceArray H m N s ℂ),
        0 < Fintype.card (sliceData H m N s) →
        ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) ≤ (auxU k (M i):ℝ)/2 →
        AtNode b k len (M i) (D i) e η β E a C (initial i) target sample →
        AtAccuracy (auxU k (M i)) (M i) (δ i) (f i) (g i) ((M i:ℝ)*D i^(2*a))
          (smoothR (M i)) target sample := by
  have h := floor_scale hm hd hr hl
  obtain ⟨δ,g,hδ,hg,shape⟩ := shapeBudget h hk hη b β
  refine ⟨δ,fun i => (stationWeight (smoothR (M i)) (initial i))⁻¹,g,hδ,
    fun c _ => stationWeight_negligible h k initial hi c,hg,?_⟩
  intro target
  filter_upwards [hd.eventually (eventually_ge_atTop 0),shape,realEnvelopeScale hm hd hr hl hk ha E len,
    realOrdinaryLoss hm hd hr hl k a (E+3) ha e C,realStrongLoss hm hd hr hl ha (by linarith : 0 ≤ E+3) (target.getD 0) e C,
    h.m_top.eventually (eventually_ge_atTop 10),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (len:ℝ)),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 40)]
    with i hd₀ hshape hscale ho hs hm hr hlen hu
  intro H m N s sample hd hw node
  obtain ⟨hW,hWR,_⟩ := stationWeight_bounds (δ := initial i) (smoothR_pos (M i))
  have hp : 0 ≤ (M i:ℝ)*D i^(2*a) := by positivity
  cases target with
  | none =>
    refine compressNode (node := node) hm (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hW hWR hr hlen hu hd hw (hshape H m N s) (hscale _ (.inl rfl)) ?_
    exact ho _ _ _ _ le_rfl le_rfl le_rfl le_rfl
  | some r =>
    refine compressNode (node := node) hm hp (by positivity) (by positivity)
      (by positivity) hW hWR hr hlen hu hd hw (hshape H m N s) (hscale _ (.inr rfl)) ?_
    exact hs _ _ _ _ le_rfl le_rfl le_rfl le_rfl

#print axioms uniformCompression
end Q484.TraceNext
