import Q473Plus.Exact.RealizationIndex
import Q473Plus.Exact.RealizationLift

namespace Q473Plus.Exact.Words

variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] {n : ℕ}

/-- Reduction of the two actual weighted matrix actions in the coordinates
of the lattice with the specified row and column depths. -/
def integralImage (f : R →+* K) (p : R) (a s : ℕ) (first last middle : Fin n)
    (v : (Fin n → K) × (Fin n → K)) : Prop :=
  ∃ (X Y : Matrix (Fin n) (Fin n) R) (x y : Fin n → R),
    (weighted p a s X).trace = 0 ∧ (weighted p a s Y).trace = 0 ∧
    (∀ i, weighted p a s X i last + weighted p a s Y i middle =
      p ^ rowDepth a n s i.val * x i) ∧
    (∀ j, -weighted p a s X first j = p ^ colDepth a s j.val * y j) ∧
    (f ∘ x, f ∘ y) = v

theorem integral_iff (f : R →+* K) (sur : Function.Surjective f)
    (p : R) (hp : f p = 0) (hne : p ≠ 0) (a s : ℕ) (hs : 0 < s) (hlt : s ≤ n)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (v : (Fin n → K) × (Fin n → K)) :
    integralImage f p a s first last middle v ↔
    v ∈ readoutImage first last middle (fun i => leading K a n s i.val middle.val) := by
  have tr (X : Matrix (Fin n) (Fin n) R) :
      (weighted p a s X).trace = 0 ↔ X.trace = 0 := by
    rw [weighted_trace p a s hs hlt, mul_eq_zero, or_iff_right (pow_ne_zero _ hne)]
  have mapped (X : Matrix (Fin n) (Fin n) R) (hx : (weighted p a s X).trace = 0) :
      (X.map f).trace = 0 := by
    have e := congrArg f ((tr X).mp hx)
    simpa [Matrix.trace, map_sum] using e
  constructor
  · rintro ⟨X,Y,x,y,hX,hY,hx,hy,rfl⟩
    obtain ⟨x',y',hx',hy',he⟩ := weighted_readout f p hp a s hlt first last middle hf hl X Y
    have ex : x = x' := funext fun i =>
      mul_left_cancel₀ (pow_ne_zero _ hne) ((hx i).symm.trans (hx' i))
    have ey : y = y' := funext fun j =>
      mul_left_cancel₀ (pow_ne_zero _ hne) ((hy j).symm.trans (hy' j))
    exact ⟨X.map f,Y.map f,mapped X hX,mapped Y hY,by rw [ex,ey,he]⟩
  · rintro ⟨X,Y,hX,hY,rfl⟩
    obtain ⟨A,hA,eA⟩ := lift_trace f sur first X hX
    obtain ⟨B,hB,eB⟩ := lift_trace f sur first Y hY
    obtain ⟨x,y,hx,hy,he⟩ := weighted_readout f p hp a s hlt first last middle hf hl A B
    exact ⟨A,B,x,y,(tr A).mpr hA,(tr B).mpr hB,hx,hy,by rw [he,eA,eB]⟩

theorem integral_word (f : R →+* K) (sur : Function.Surjective f)
    (p : R) (hp : f p = 0) (hne : p ≠ 0) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ) :
    ∃ (first last middle : Fin n) (H : AddSubgroup ((Fin n → K) × (Fin n → K))),
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      (∀ v, v ∈ H ↔ integralImage f p ((r * 2 ^ h) / n) ((r * 2 ^ h) % n)
        first last middle v) ∧
      Nat.card (((Fin n → K) × (Fin n → K)) ⧸ H) = Nat.card K ^ w h := by
  obtain ⟨first,last,middle,hf,hl,hm,hcard⟩ := readout_word K bits period hq cop hu hun hr frac h
  have hs := (orbit bits period hq (denominator hq hu hun cop frac).1 hu hun hr frac h).1
  exact ⟨first,last,middle,readoutImage first last middle
    (fun i => leading K ((r * 2 ^ h) / n) n ((r * 2 ^ h) % n) i.val middle.val),
    hf,hl,hm,fun v => (integral_iff f sur p hp hne _ _ hs
      (Nat.mod_lt _ (by omega : 0 < n)).le first last middle hf hl v).symm,hcard⟩

open Finset

theorem total_depth (n t : ℕ) (hn : 0 < n) :
    (∑ i ∈ range n, rowDepth (t / n) n (t % n) i) +
      (∑ i ∈ range n, colDepth (t / n) (t % n) i) = 2 * t := by
  have hm := (Nat.mod_lt t hn).le
  rw [row_sum hm, col_sum hm, mul_comm (t / n), Nat.div_add_mod, two_mul]

end Q473Plus.Exact.Words
