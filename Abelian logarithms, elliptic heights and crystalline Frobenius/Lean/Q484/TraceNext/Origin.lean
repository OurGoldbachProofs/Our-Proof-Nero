import Q484.Smooth.GlobalSubboxBound

namespace Q484.TraceNext
open Q484.Smooth Q484.Corners

/-- Each coordinate minimum can be attained at a different point.
The vector of minima is constant throughout the cell. -/
theorem commonCorner {I G C : Type} [Fintype I] (cell : I → C) (freq : I → G → ℤ) :
    ∃ pick : I → G → I, (∀ i j, cell (pick i j) = cell i) ∧
      (∀ i i', cell i = cell i' → ∀ j, freq (pick i j) j = freq (pick i' j) j) ∧
      ∀ i j, freq (pick i j) j ≤ freq i j := by
  classical
  have h (i : I) (j : G) : ∃ p, cell p = cell i ∧
      ∀ u, cell u = cell i → freq p j ≤ freq u j := by
    let s := Finset.univ.filter (fun p => cell p = cell i)
    have hs : s.Nonempty := ⟨i, by simp [s]⟩
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun p => freq p j) hs
    exact ⟨p, (Finset.mem_filter.mp hp).2, fun u hu =>
      hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩
  choose pick hp hmin using h
  refine ⟨pick, hp, ?_, fun i j => hmin i j i rfl⟩
  intro i i' hi j
  exact le_antisymm (hmin i j _ ((hp i' j).trans hi.symm))
    (hmin i' j _ ((hp i j).trans hi))

variable {α β C Ξ : Type} {d k N J : ℕ}
local notation "Rows" => ((α × β → JetIndex d J) × (Fin k → Fin N))
local notation "Slots" => (α × β × Fin d)

def jetFrequency (e : Fin k ≃ Slots) (p : Rows) (j : Slots) : ℤ :=
  boxPosition (jetOrigin N e) p (e.symm j)

/-- The decomposition works for any choice of integral corner constant on
the common boxes, provided each coordinate is attained in its box. -/
theorem jetCornerAt (e : Fin k ≃ Slots) (cell : Rows → C) (B : ℕ)
    (mat : Ξ → Matrix Rows Rows ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (origin : Rows → Slots → ℤ)
    (hfixed : ∀ i j, cell i = cell j → origin i = origin j)
    (hpick : ∀ p j, ∃ q, cell q = cell p ∧ origin p j = jetFrequency e q j) :
    ∃ offset : Ξ → Rows → Slots → ℤ,
      (∀ l i j, mat l i j ≠ 0 → origin i = origin j) ∧
      (∀ i j, ‖(origin i j : ℂ)‖ ≤ (N : ℝ) * J) ∧
      (∀ l i j, (offset l i j).natAbs ≤ B) ∧
      ∀ l p j, origin p j + offset l p j = boxPosition (jetOrigin N e) p (e.symm j) := by
  refine ⟨fun _ p j => jetFrequency e p j - origin p j,
    fun l i j h => hfixed i j (hcell l i j h), ?_, ?_, ?_⟩
  · intro p j
    obtain ⟨q, _, hq⟩ := hpick p j
    rw [hq]
    simpa only [subboxOrigin, Nat.mod_one, Nat.cast_zero, sub_zero, jetFrequency,
      boxPosition] using subboxOrigin_bound e 1 q j
  · intro l p j
    obtain ⟨q, hc, hq⟩ := hpick p j
    dsimp only
    rw [hq]
    exact hdiam p q hc.symm j
  · intro l p j
    change origin p j + (jetFrequency e p j - origin p j) = jetFrequency e p j
    omega

/-- Paper lines 315–318, 643–646. Arbitrary common boxes with bounded
coordinate diameters, including partial boxes and unequal side lengths. -/
theorem jetCornerData [Fintype α] [Fintype β] (e : Fin k ≃ Slots) (cell : Rows → C)
    (B : ℕ) (mat : Ξ → Matrix Rows Rows ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j) :
    ∃ (origin : Rows → Slots → ℤ) (offset : Ξ → Rows → Slots → ℤ),
      (∀ l i j, mat l i j ≠ 0 → origin i = origin j) ∧
      (∀ i j, ‖(origin i j : ℂ)‖ ≤ (N : ℝ) * J) ∧
      (∀ l i j, (offset l i j).natAbs ≤ B) ∧
      ∀ l p j, origin p j + offset l p j = boxPosition (jetOrigin N e) p (e.symm j) := by
  classical
  obtain ⟨pick, hp, he, _⟩ := commonCorner cell (jetFrequency e)
  refine ⟨fun p j => jetFrequency e (pick p j) j, ?_⟩
  exact jetCornerAt e cell B mat hdiam hcell _ (fun i j h => funext (he i j h))
    (fun p j => ⟨pick p j, hp p j, rfl⟩)

end Q484.TraceNext
