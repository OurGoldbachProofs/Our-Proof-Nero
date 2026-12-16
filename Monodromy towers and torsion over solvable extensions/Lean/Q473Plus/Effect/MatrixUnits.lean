import Q473Plus.Effect.Blocks

namespace Q473Plus.Effect.Swap

variable {N K : Type*} [Fintype N] [DecidableEq N] [Field K]

/-- Standard and multiplicity coordinates in a split representation. -/
structure Coordinates (N : Type*) where
  block : N → ℕ
  row : N → ℕ
  copy : N → ℕ
  index : ℕ → ℕ → ℕ → N
  recover : ∀ x, index (block x) (row x) (copy x) = x
  rectangular : ∀ x y, block x = block y →
    let z := index (block x) (row y) (copy x)
    block z = block x ∧ row z = row y ∧ copy z = copy x
  units : Finset (ℕ × ℕ × ℕ)
  complete : ∀ x y, block x = block y → (block x, row y, row x) ∈ units
  mult : ℕ → ℕ

variable (C : Coordinates N)

def unitEntry (t : ℕ × ℕ × ℕ) (a x : N) : K :=
  if C.block x = t.1 ∧ C.row x = t.2.2 ∧ a = C.index t.1 t.2.1 (C.copy x)
    then 1 else 0

def splitSwap : Matrix (N × N) (N × N) K :=
  Matrix.of fun ab xy => ∑ t ∈ C.units,
    unitEntry C t ab.1 xy.1 *
      (unitEntry C (t.1,t.2.2,t.2.1) ab.2 xy.2 * (C.mult t.1 : K)⁻¹)

def exchanged (x y : N) : N × N :=
  (C.index (C.block x) (C.row y) (C.copy x),
   C.index (C.block y) (C.row x) (C.copy y))

theorem splitSwap_apply (x y : N) :
    (splitSwap C : Matrix _ _ K).mulVec (Pi.single (x,y) 1) =
      if C.block x = C.block y then
        (C.mult (C.block x) : K)⁻¹ • Pi.single (exchanged C x y) 1
      else 0 := by
  funext ab
  rcases ab with ⟨a,b⟩
  rw [Matrix.mulVec_single_one]
  change (∑ t ∈ C.units, unitEntry C t a x *
    (unitEntry C (t.1,t.2.2,t.2.1) b y * (C.mult t.1 : K)⁻¹)) = _
  by_cases he : C.block x = C.block y
  · rw [ite_eq_left he, Finset.sum_eq_single_of_mem _ (C.complete x y he)]
    · simp [unitEntry, Pi.single_apply, exchanged, he, Prod.ext_iff]
      split_ifs <;> simp_all
    · intro t _ ht
      simp only [unitEntry]
      split_ifs with h1 h2
      · exact (ht (Prod.ext h1.1.symm (Prod.ext h2.2.1.symm h1.2.1.symm))).elim
      all_goals simp
  · rw [ite_eq_right he, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    simp only [unitEntry]
    split_ifs with h1 h2
    · exact (he (h1.1.trans h2.1.symm)).elim
    all_goals simp

theorem splitSwap_identity (n : ℕ)
    (multiplicities : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ n ∧
      (C.mult (C.block x) : K) ≠ 0) :
    swapPoly (splitSwap C : Matrix _ _ K) n = 0 := by
  apply block_identity
  rintro ⟨x,y⟩
  by_cases h : C.block x = C.block y
  · obtain ⟨hl, hu, hn⟩ := multiplicities x
    refine Or.inr ⟨exchanged C x y, C.mult (C.block x), hl, hu, hn,
      by rw [splitSwap_apply, ite_eq_left h], ?_⟩
    obtain ⟨ha, hr, hc⟩ := C.rectangular x y h
    obtain ⟨hb, hs, hd⟩ := C.rectangular y x h.symm
    unfold exchanged
    rw [splitSwap_apply, ite_eq_left (ha.trans (h.trans hb.symm)), ha]
    unfold exchanged
    rw [ha, hb, hr, hs, hc, hd, C.recover, C.recover]
  · exact Or.inl (by rw [splitSwap_apply, ite_eq_right h])

end Q473Plus.Effect.Swap

