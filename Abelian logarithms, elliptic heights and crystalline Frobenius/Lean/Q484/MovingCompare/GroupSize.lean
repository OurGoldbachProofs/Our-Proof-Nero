import Q484.MovingCompare.GroupScale
import Q484.MovingCompare.WordSize
namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Smooth

set_option maxHeartbeats 1600000 in
theorem eventual_group_size {m D : ℕ → ℕ} (h : PaperScale m D) (k c C : ℕ) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
    let u := auxU k (m i)
    let len := k * (3 * 2^k)
    ∀ (B : ℕ), (B:ℝ) ≤ m i*R^(C+101) →
    let W := (m i:ℝ)*R^((C+130:ℕ):ℝ)
    ∀ {F X S : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
      (Z : S → Matrix X X F) (T : ℕ) (aMax Hbudget : ℝ),
      (T:ℝ) ≤ 4*R^62 → Fintype.card X ≤ 2^u →
      0 ≤ aMax → aMax ≤ m i*R^(C+101) → Hbudget ≤ m i*R^(C+101) →
    let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + extra) * Real.log 2
    (∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t z).length ≤ length) →
        ((Fintype.card X : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x Z digits budget bound)) →
    ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
      (∀ t z, (digits t z).length ≤ len) →
      Nonempty (WordSize (n := n) (l := l) x Z digits W ((2:ℝ)^W)) := by
  filter_upwards [eventual_group_window h k c C] with i hi
  intro R u len B hb W F X S _ _ _ _ Z T aMax Hbudget ht hd ha ha' hh extra height hw n l x digits hl
  obtain ⟨_,_,hB,hlog⟩ := hi B hb T _ aMax Hbudget ht hd ha ha' hh
  unfold W
  rw [Real.rpow_natCast]
  exact hw digits (fun t z _ => hl t z) hB hlog

end Q484.MovingCompare
