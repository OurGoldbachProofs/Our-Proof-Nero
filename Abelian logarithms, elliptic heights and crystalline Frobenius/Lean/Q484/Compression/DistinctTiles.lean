import Q484.Compression.TileLabels

namespace Q484.Compression

variable {ι : Type*} [DecidableEq ι] {r : ℕ}
    (N : ℕ) (q : ι → ℕ) (a : ι)

/-- In units of N, move consecutive rectangles by q a along axis a. -/
def distinctTileBase (s : Fin r) (i : ι) : ℤ :=
  if i = a then (q i : ℤ) * s.val else 0

def distinctFrequency (j : Fin r × faceBox (fun i => N * q i)) : ι → ℤ :=
  frequency (fun i => N * q i) (fun s i => (N : ℤ) * distinctTileBase q a s i) j

theorem distinctFrequency_axis (j : Fin r × faceBox (fun i => N * q i)) :
    distinctFrequency N q a j a = ((finProdFinEquiv (j.1,j.2 a)).val : ℤ) := by
  change (N : ℤ) * distinctTileBase q a j.1 a + (j.2 a).val =
    (((j.2 a).val + N * q a * j.1.val : ℕ) : ℤ)
  simp [distinctTileBase, mul_assoc, add_comm]

theorem distinctFrequency_injective :
    Function.Injective (distinctFrequency (r := r) N q a) := by
  intro x y h
  have ha := congrFun h a
  rw [distinctFrequency_axis, distinctFrequency_axis] at ha
  have he : (x.1, x.2 a) = (y.1, y.2 a) :=
    finProdFinEquiv.injective (Fin.ext (Int.ofNat_inj.mp ha))
  have hr := congrArg Prod.fst he
  change x.1 = y.1 at hr
  refine Prod.ext hr ?_
  funext i
  have hi := congrFun h i
  apply Fin.ext
  simpa [distinctFrequency, frequency, hr] using hi

theorem distinctFrequency_bound (j : Fin r × faceBox (fun i => N * q i)) (i : ι) :
    (distinctFrequency N q a j i).natAbs < (if i = a then r else 1) * (N * q i) := by
  by_cases h : i = a
  · subst i
    rw [distinctFrequency_axis, ite_eq_left rfl, Int.natAbs_natCast]
    exact (finProdFinEquiv (j.1,j.2 a)).isLt
  · simp [distinctFrequency, frequency, distinctTileBase, h]

theorem distinctFrequency_separated {S : Type*} (z : (ι → ℤ) → S)
    (hz : Function.Injective z) :
    Function.Injective (fun j : Fin r × faceBox (fun i => N * q i) =>
      z (distinctFrequency N q a j)) :=
  hz.comp (distinctFrequency_injective N q a)

end Q484.Compression
