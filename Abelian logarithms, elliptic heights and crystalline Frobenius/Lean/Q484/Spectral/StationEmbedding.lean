import Q484.Spectral.StationTriangle
import Q484.Spectral.StationHull

namespace Q484.Spectral
noncomputable section

def chainPosition (s : ℕ) (U : ℝ) : ChainSites s → ℝ × ℝ
  | .inl j => (j.val, 0)
  | .inr i => stationPoint (U ^ 20)⁻¹ (stationAbscissa s U (i.val + 1))

def extendedPosition (s : ℕ) (U : ℝ) : ExtendedSites s → ℝ × ℝ
  | .inl j => chainPosition s U j
  | .inr i => (stationAbscissa s U (i.val + 1), 0)

theorem chainPosition_range (s : ℕ) (U : ℝ) :
    Set.range (chainPosition s U) = stationSet s U (U ^ 20)⁻¹ := by
  ext p
  simp only [stationSet, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨i | i, rfl⟩
    · fin_cases i <;> simp [chainPosition]
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨.inl 0, by simp [chainPosition]⟩
    · exact ⟨.inl 1, by simp [chainPosition]⟩
    · exact ⟨.inr i, rfl⟩

theorem extendedPosition_range (s : ℕ) (U : ℝ) :
    Set.range (extendedPosition s U) = stationSet s U (U ^ 20)⁻¹ ∪
      Set.range (fun i : Fin s => (stationAbscissa s U (i.val + 1), (0 : ℝ))) := by
  rw [← chainPosition_range]
  ext p
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩

variable {s : ℕ} {U : ℝ}

theorem extendedPosition_injective (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U) :
    Function.Injective (extendedPosition s U) := by
  have hU : 0 < U := by linarith
  let x := fun i : Fin s => stationAbscissa s U (i.val + 1)
  obtain ⟨_, _, hb, hd, _⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsize
  have hp (i : Fin s) : 0 < x i := by
    have h := (hb i.val i.isLt).2.1
    have he : (U ^ 3)⁻¹ < 1/2 := by
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by
        calc (2 : ℝ) < 40 ^ 3 := by norm_num
             _ ≤ U ^ 3 := pow_le_pow_left₀ (by norm_num) hu _)
    exact lt_of_lt_of_le (sub_pos.mpr he) h
  have hx (i : Fin s) : x i < 1 := (hb i.val i.isLt).2.2.trans_lt (by norm_num)
  have hlt (a b : ℕ) (hab : a < b) (hbs : b ≤ s) :
      stationAbscissa s U a < stationAbscissa s U b := by
    induction b with
    | zero => omega
    | succ b ih =>
      have step := sub_pos.mp (lt_of_lt_of_le (by positivity : 0 < (U ^ 4)⁻¹)
        (hd b (by omega)))
      by_cases e : a = b
      · rw [e]
        exact step
      · exact (ih (by omega) (by omega)).trans step
  have hi : Function.Injective x := by
    have hm : StrictMono x := fun i j h =>
      hlt (i.val + 1) (j.val + 1) (Nat.succ_lt_succ h) j.isLt
    exact hm.injective
  have hy (i : Fin s) : 0 < 2 * (U ^ 20)⁻¹ * x i :=
    mul_pos (by positivity) (hp i)
  have hn (j : Fin 2) (i : Fin s) : (j.val : ℝ) ≠ x i := by
    fin_cases j
    · simpa using (hp i).ne
    · simpa using (hx i).ne'
  rintro ((j | i) | i) ((k | l) | l) h
  · have he : (j.val : ℝ) = k.val := congrArg Prod.fst h
    have hj : j = k := Fin.ext (by exact_mod_cast he)
    rw [hj]
  · exact (hn j l (congrArg Prod.fst h)).elim
  · exact (hn j l (congrArg Prod.fst h)).elim
  · exact (hn k i (congrArg Prod.fst h.symm)).elim
  · rw [hi (show x i = x l from congrArg Prod.fst h)]
  · exact ((hy i).ne' (congrArg Prod.snd h)).elim
  · exact (hn k i (congrArg Prod.fst h.symm)).elim
  · exact ((hy l).ne (congrArg Prod.snd h)).elim
  · rw [hi (show x i = x l from congrArg Prod.fst h)]

theorem chainPosition_injective (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U) :
    Function.Injective (chainPosition s U) := by
  intro i j h
  exact Sum.inl.inj (extendedPosition_injective hs hu hsize
    (show extendedPosition s U (.inl i) = extendedPosition s U (.inl j) from h))

end
end Q484.Spectral
