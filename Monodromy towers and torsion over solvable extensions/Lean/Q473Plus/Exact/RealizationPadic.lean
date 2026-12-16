import Q473Plus.Exact.RealizationFormula

namespace Q473Plus.Exact.Words

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

def coordinateReduction (p n t : ℕ) [Fact p.Prime] :
    ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) →+
      (((i : Fin n) → ZMod (p ^ rowDepth (t / n) n (t % n) i.val)) ×
      ((j : Fin n) → ZMod (p ^ colDepth (t / n) (t % n) j.val))) where
  toFun z := (fun i => PadicInt.toZModPow _ (z.1 i),
    fun j => PadicInt.toZModPow _ (z.2 j))
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

theorem coordinateReduction_surjective (p n t : ℕ) [Fact p.Prime] :
    Function.Surjective (coordinateReduction p n t) := by
  rintro ⟨x,y⟩
  refine ⟨(fun i => ((x i).val : ℤ_[p]), fun j => ((y j).val : ℤ_[p])), ?_⟩
  apply Prod.ext
  · funext i
    simp [coordinateReduction]
  · funext j
    simp [coordinateReduction]

theorem standard_index (p n t : ℕ) [Fact p.Prime] (hn : 0 < n) :
    (coordinateReduction p n t).ker.index = p ^ (2*t) :=
  depth_index p t hn _ (coordinateReduction_surjective p n t)

def residueReduction (p n : ℕ) [Fact p.Prime] :
    ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) →+ ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  toFun z := (fun i => PadicInt.toZMod (z.1 i), fun j => PadicInt.toZMod (z.2 j))
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

theorem residueReduction_surjective (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (residueReduction p n) := by
  rintro ⟨x,y⟩
  refine ⟨(fun i => ((x i).val : ℤ_[p]), fun j => ((y j).val : ℤ_[p])), ?_⟩
  apply Prod.ext
  · funext i
    simp [residueReduction]
  · funext j
    simp [residueReduction]

def coordinateScale (p n t : ℕ) [Fact p.Prime] :
    ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) where
  toFun z := (fun i => (p : ℤ_[p]) ^ rowDepth (t / n) n (t % n) i.val * z.1 i,
    fun j => (p : ℤ_[p]) ^ colDepth (t / n) (t % n) j.val * z.2 j)
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp [mul_add]

theorem scale_injective (p n t : ℕ) [Fact p.Prime] :
    Function.Injective (coordinateScale p n t) := by
  intro x y e
  have hn : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  apply Prod.ext
  · funext i
    exact mul_left_cancel₀ (pow_ne_zero (rowDepth (t/n) n (t%n) i.val) hn)
      (congrFun (congrArg Prod.fst e) i)
  · funext j
    exact mul_left_cancel₀ (pow_ne_zero (colDepth (t/n) (t%n) j.val) hn)
      (congrFun (congrArg Prod.snd e) j)

theorem scale_range (p n t : ℕ) [Fact p.Prime] :
    (coordinateScale p n t).range = (coordinateReduction p n t).ker := by
  have div (x : ℤ_[p]) (d : ℕ) :
      PadicInt.toZModPow d x = 0 ↔ (p : ℤ_[p]) ^ d ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change coordinateReduction p n t (coordinateScale p n t x) = 0
    apply Prod.ext
    · funext i
      exact (div _ (rowDepth (t/n) n (t%n) i.val)).mpr ⟨x.1 i,rfl⟩
    · funext j
      exact (div _ (colDepth (t/n) (t%n) j.val)).mpr ⟨x.2 j,rfl⟩
  · intro h
    change coordinateReduction p n t z = 0 at h
    choose x hx using fun i : Fin n =>
      (div (z.1 i) (rowDepth (t/n) n (t%n) i.val)).mp (congrFun (congrArg Prod.fst h) i)
    choose y hy using fun j : Fin n =>
      (div (z.2 j) (colDepth (t/n) (t%n) j.val)).mp (congrFun (congrArg Prod.snd h) j)
    exact ⟨(x,y), Prod.ext (funext fun i => (hx i).symm) (funext fun j => (hy j).symm)⟩

end

end Q473Plus.Exact.Words
