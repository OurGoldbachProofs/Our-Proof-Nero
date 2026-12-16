import Q484.Arch.Axis
import Q484.Arch.Box
import Q484.Arch.Mode
import Q484.Arch.BlockNorm
import Q484.Local.Boundary

namespace Q484.Arch

variable {α : Type*} [Fintype α] [DecidableEq α] {d N L R : ℕ}

def frequency (ν : α → Fin d → ℕ) (x : α × (Fin d → Fin N)) : Fin d → ℤ :=
  fun i => ((x.2 i).val : ℤ) + ((N * ν x.1 i : ℕ) : ℤ)

def frequencyBox (L R : ℕ) (x : α × (Fin d → Fin N)) : α × (Fin d → ℕ) :=
  (x.1, fun i => axisLabel L R (x.2 i))

private theorem residue_eq {a b : Fin N} {u v L : ℕ}
    (ha : L ≤ a.val) (ha' : a.val + L < N)
    (h : (b.val : ℤ) + ((N * v : ℕ) : ℤ) ≤ a.val + ((N * u : ℕ) : ℤ) + L)
    (h' : (a.val : ℤ) + ((N * u : ℕ) : ℤ) ≤ b.val + ((N * v : ℕ) : ℤ) + L) :
    u = v ∧ b.val ≤ a.val + L ∧ a.val ≤ b.val + L := by
  have he : u = v := by
    rcases lt_trichotomy u v with huv | huv | huv
    · have hh := Nat.mul_le_mul_left N (show u + 1 ≤ v from huv)
      rw [Nat.mul_succ] at hh
      omega
    · exact huv
    · have hh := Nat.mul_le_mul_left N (show v + 1 ≤ u from huv)
      rw [Nat.mul_succ] at hh
      omega
  subst v
  omega

omit [Fintype α] [DecidableEq α] in
theorem frequency_injective (ν : α → Fin d → ℕ) (hν : Function.Injective ν) :
    Function.Injective (frequency (N := N) ν) := by
  intro x y h
  have hi (i : Fin d) := residue_eq (a := x.2 i) (b := y.2 i) (L := 0)
    (u := ν x.1 i) (v := ν y.1 i) (Nat.zero_le _) (by simp)
    (by simpa [frequency] using (congrFun h i).ge)
    (by simpa [frequency] using (congrFun h i).le)
  exact Prod.ext (hν (funext fun i => (hi i).1))
    (funext fun i => Fin.ext (by have := (hi i).2; omega))

omit [DecidableEq α] in
theorem frequency_local (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N)
    (x y : α × (Fin d → Fin N)) (hx : x ∉ boxBad α d (axisBad N L R))
    (u : Fin d → ℤ) (hu : ∀ i, |u i| ≤ L) (he : frequency ν y = frequency ν x + u) :
    frequencyBox L R y = frequencyBox L R x := by
  have hi (i : Fin d) : ν x.1 i = ν y.1 i ∧ axisLabel L R (y.2 i) = axisLabel L R (x.2 i) := by
    have ha : x.2 i ∉ axisBad N L R := by
      intro h
      exact hx ((mem_boxBad α d x).mpr ⟨i, h⟩)
    obtain ⟨ha₁, ha₂, ha₃⟩ := (axis_partition hl hr hn).2.2 _ ha
    have hs := congrFun he i
    simp only [frequency, Pi.add_apply] at hs
    have hu' := abs_le.mp (hu i)
    obtain ⟨h₁, h₂, h₃⟩ := residue_eq (a := x.2 i) (b := y.2 i)
      (u := ν x.1 i) (v := ν y.1 i) ha₁ ha₂ (by omega) (by omega)
    exact ⟨h₁, ha₃ _ h₂ h₃⟩
  exact Prod.ext (hν (funext fun i => (hi i).1.symm)) (funext fun i => (hi i).2)

theorem frequency_rank (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N)
    (s : Finset (Fin d → ℤ)) (hs : ∀ u ∈ s, ∀ i, |u i| ≤ L)
    (c : (Fin d → ℤ) → ℂ)
    (A : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ)
    (ha : ∀ x ∉ boxBad α d (axisBad N L R), ∀ y,
      A y x = (∑ u ∈ s, c u • modeMatrix (frequency ν) u) y x) :
    let M := ∑ u ∈ s, c u • modeMatrix (frequency (N := N) ν) u
    (A - blockMask (frequencyBox L R) M).rank * R ^ 40 ≤
      2 * d * Fintype.card (α × (Fin d → Fin N)) := by
  intro M
  refine le_trans (Nat.mul_le_mul_right _ (Q484.Local.offBox_rank _ (boxBad α d
    (axisBad N L R)) ?_)) (boxBad_card α d _ (axis_partition hl hr hn).1)
  intro x hx y
  rw [Matrix.sub_apply, ha x hx y, sub_eq_zero]
  change M y x = _
  by_cases he : frequencyBox L R y = frequencyBox L R x
  · simp [blockMask, he]
  have hz : M y x = 0 := by
    unfold M
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hh : frequency ν y ≠ frequency ν x + u :=
      fun h => he (frequency_local ν hν hl hr hn x y hx u (hs u hu) h)
    simp [modeMatrix, hh]
  simp [blockMask, he, hz]

theorem frequency_norm (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (L R : ℕ) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (A : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ) :
    let M := ∑ u ∈ s, c u • modeMatrix (frequency (N := N) ν) u
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α × (Fin d → Fin N))
    ‖T (blockMask (frequencyBox L R) M)‖ ≤ ∑ u ∈ s, ‖c u‖ ∧
      ‖T (A - blockMask (frequencyBox L R) M)‖ ≤ ‖T A‖ + ∑ u ∈ s, ‖c u‖ := by
  intro M T
  have he : ‖T (blockMask (frequencyBox L R) M)‖ ≤ ∑ u ∈ s, ‖c u‖ :=
    (blockMask_opNorm_le _ _).trans (modeSum_opNorm_le _ (frequency_injective ν hν) s c)
  refine ⟨he, ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl he)

end Q484.Arch
