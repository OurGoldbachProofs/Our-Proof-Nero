import Q484.JointCrystal.Coordinates
import Q484.Stopping.Space

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping
noncomputable section
open scoped Classical

abbrev FrameWord (ι κ : Type) (k : ℕ) := Fin k → Col ι κ
variable {ι κ : Type} {k : ℕ}

def pureSystem (F : Set (FrameWord ι κ k → ℤ)) :
    Matrix (F ⊕ {w : FrameWord ι κ k // ¬ pureWord w}) (FrameWord ι κ k) ℤ :=
  Matrix.of fun l i => Sum.elim (fun f : F => f.val i)
    (fun w : {w : FrameWord ι κ k // ¬ pureWord w} => if i = w.val then 1 else 0) l

theorem pureSystem_size (F : Set (FrameWord ι κ k → ℤ)) (b : ℕ)
    (h : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^b) :
    ∀ l i, (pureSystem F l i).natAbs ≤ 2^b := by
  rintro (f|w) i
  · exact h f.val f.property i
  · by_cases he : i = w.val
    · simpa [pureSystem,he] using (Nat.one_le_pow b 2 (by decide))
    · simp [pureSystem,he]

variable [Fintype (Col ι κ)]
theorem pureSystem_eq (K : Type) [Field K] (F : Set (FrameWord ι κ k → ℤ))
    (y : FrameWord ι κ k → K) :
    y ∈ equationSpace K F ⊓ pureSpace K ι κ k ↔
      ∀ l, ∑ i, (pureSystem F l i : K) * y i = 0 := by
  rw [Submodule.mem_inf,equationSpace_iff,mem_pureSpace]
  constructor
  · rintro ⟨h,hp⟩ (f|w)
    · exact h f.val f.property
    · simpa [pureSystem,ite_mul] using hp w.val w.property
  · intro h
    refine ⟨fun f hf => h (.inl ⟨f,hf⟩), ?_⟩
    intro i hi
    simpa [pureSystem,ite_mul] using h (.inr ⟨i,hi⟩)

end
end Q484.JointCrystal
